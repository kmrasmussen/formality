// The demo page's script, as a file: the page is served under
// `ResponseSecurity.staticFiles` (`default-src 'self'`, nothing inline), so an
// inline <script> would not run.
document.getElementById('go').onclick = async () => {
    const res = await fetch('/api/sum', {
        method: 'POST',
        headers: {
            'Content-Type': 'application/json'
        },
        body: JSON.stringify({
            name: document.getElementById('name').value,
            a: Number(document.getElementById('a').value),
            b: Number(document.getElementById('b').value)
        })
    });
    document.getElementById('out').textContent = await res.text();
};
