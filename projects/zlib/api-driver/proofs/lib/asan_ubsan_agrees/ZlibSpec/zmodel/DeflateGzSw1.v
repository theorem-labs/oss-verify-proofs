(*              GZH_BLIND chunk 1 (generated; see DeflateGzSw0) *)
(*              speed edition (          ) of      's           build_tree, gen_bitlen, gen_bitlen_loop3 and
   build_tree_loop4 are proved by hand (field rewrites, the small local rewrite base gz1, one case per condition;
   build_tree_loop4 through three Local Definition stages and a split lemma by reflexivity). Every statement and every
   other proof is unchanged. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreesTab DeflateLz DeflateBlk Deflate DeflateGz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateGzSw0.
Local Open Scope Z_scope.

Lemma gzsw_set_Freq : forall (s : deflate_state) (t : tree_id) (n : Z) (v : Z) (g : Z),
  set_Freq (set_gzhead s g) t n v = set_gzhead (set_Freq s t n v) g.
Proof. intros; cbv beta iota delta [set_Freq]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_Freq : gzsw.
(* MANUAL post (zd/gzsw/gen/manual.v): set_Freq *)
(** the alias set_Code := set_Freq *)
Lemma gzsw_set_Code : forall (s : deflate_state) (t : tree_id) (n v : Z) (g : Z),
  set_Code (set_gzhead s g) t n v = set_gzhead (set_Code s t n v) g.
Proof. intros. unfold set_Code. apply gzsw_set_Freq. Qed.
#[export] Hint Rewrite gzsw_set_Code : gzsw.

(* the rewrites of the hand proofs below: only the lemmas they need (not the whole gzsw base); more are added below
   as they are proved *)
#[local] Hint Rewrite gzsw_ds_bl_count gzsw_set_bl_count gzsw_ds_heap_len gzsw_set_heap_len gzsw_ds_heap_max
  gzsw_set_heap_max gzsw_heap_set gzsw_depth_set gzsw_set_Dad gzsw_set_Len gzsw_Len gzsw_Freq gzsw_max_code
  gzsw_build_tree_loop1 gzsw_set_Freq gzsw_set_opt_len gzsw_ds_opt_len gzsw_set_static_len gzsw_ds_static_len
  gzsw_if : gz1.

Lemma gzsw_build_tree_loop2 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (g : Z),
  build_tree_loop2 fuel (set_gzhead s g) t max_code = gzP g (build_tree_loop2 fuel s t max_code).
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s t max_code g; [reflexivity|].
  cbv beta iota delta [build_tree_loop2]; fold build_tree_loop2.
  rewrite gzsw_ds_heap_len. destruct (Z.ltb (ds_heap_len s) 2); [|reflexivity].
  destruct (Z.ltb max_code 2); cbv beta iota zeta; autorewrite with gz1; apply IH.
Qed.
#[export] Hint Rewrite gzsw_build_tree_loop2 : gzsw.
Lemma gzsw_heap_get : forall (s : deflate_state) (i : Z) (g : Z),
  heap_get (set_gzhead s g) i = (heap_get s i).
Proof. intros; cbv beta iota delta [heap_get]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_heap_get : gzsw.
Lemma gzsw_depth_get : forall (s : deflate_state) (i : Z) (g : Z),
  depth_get (set_gzhead s g) i = (depth_get s i).
Proof. intros; cbv beta iota delta [depth_get]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_depth_get : gzsw.
Lemma gzsw_smaller : forall (s : deflate_state) (t : tree_id) (n : Z) (m : Z) (g : Z),
  smaller (set_gzhead s g) t n m = (smaller s t n m).
Proof. intros; cbv beta iota delta [smaller]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_smaller : gzsw.
Lemma gzsw_pqdownheap_loop : forall (fuel : nat) (s : deflate_state) (t : tree_id) (v : Z) (k : Z) (j : Z) (g : Z),
  pqdownheap_loop fuel (set_gzhead s g) t v k j = gzP g (pqdownheap_loop fuel s t v k j).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t v k j g; cbv beta iota delta [pqdownheap_loop]; fold pqdownheap_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_pqdownheap_loop : gzsw.
Lemma gzsw_pqdownheap : forall (s : deflate_state) (t : tree_id) (k : Z) (g : Z),
  pqdownheap (set_gzhead s g) t k = set_gzhead (pqdownheap s t k) g.
Proof. intros; cbv beta iota delta [pqdownheap]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_pqdownheap : gzsw.
Lemma gzsw_build_tree_loop3 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  build_tree_loop3 fuel (set_gzhead s g) t n = set_gzhead (build_tree_loop3 fuel s t n) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t n g; cbv beta iota delta [build_tree_loop3]; fold build_tree_loop3; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_build_tree_loop3 : gzsw.
#[local] Hint Rewrite gzsw_heap_get gzsw_depth_get gzsw_pqdownheap gzsw_build_tree_loop2 gzsw_build_tree_loop3 : gz1.

(* build_tree_loop4's body (Trees.v) in three stages *)
Local Definition gzsw1_b4a (s : deflate_state) (t : tree_id) : deflate_state :=
      let s := heap_set s SMALLEST (heap_get s (ds_heap_len s)) in
      let s := set_heap_len s (ds_heap_len s - 1) in
      pqdownheap s t SMALLEST.
Local Definition gzsw1_b4b (s : deflate_state) (n m : Z) : deflate_state :=
      let s := set_heap_max s (ds_heap_max s - 1) in
      let s := heap_set s (ds_heap_max s) n in
      let s := set_heap_max s (ds_heap_max s - 1) in
      heap_set s (ds_heap_max s) m.
Local Definition gzsw1_b4c (s : deflate_state) (t : tree_id) (node n m : Z) : deflate_state :=
      let s := set_Freq s t node (Freq s t n + Freq s t m) in
      let dn := depth_get s n in let dm := depth_get s m in
      let s := depth_set s node ((if Z.leb dm dn then dn else dm) + 1) in
      let s := set_Dad s t m node in
      let s := set_Dad s t n node in
      let s := heap_set s SMALLEST node in
      pqdownheap s t SMALLEST.

Lemma gzsw1_b4_split : forall f s t node,
  build_tree_loop4 (S f) s t node
  = let n := heap_get s SMALLEST in
    let s := gzsw1_b4a s t in
    let m := heap_get s SMALLEST in
    let s := gzsw1_b4b s n m in
    let s := gzsw1_b4c s t node n m in
    if Z.leb 2 (ds_heap_len s) then build_tree_loop4 f s t (node + 1) else s.
Proof. intros. cbv beta delta [gzsw1_b4a gzsw1_b4b gzsw1_b4c]. reflexivity. Qed.

Lemma gzsw1_b4a_gz : forall s t g, gzsw1_b4a (set_gzhead s g) t = set_gzhead (gzsw1_b4a s t) g.
Proof. intros. cbv beta delta [gzsw1_b4a]. cbv zeta. autorewrite with gz1. reflexivity. Qed.
Lemma gzsw1_b4b_gz : forall s n m g, gzsw1_b4b (set_gzhead s g) n m = set_gzhead (gzsw1_b4b s n m) g.
Proof. intros. cbv beta delta [gzsw1_b4b]. cbv zeta. autorewrite with gz1. reflexivity. Qed.
Lemma gzsw1_b4c_gz : forall s t node n m g,
  gzsw1_b4c (set_gzhead s g) t node n m = set_gzhead (gzsw1_b4c s t node n m) g.
Proof. intros. cbv beta delta [gzsw1_b4c]. cbv zeta. autorewrite with gz1. reflexivity. Qed.

Lemma gzsw_build_tree_loop4 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (node : Z) (g : Z),
  build_tree_loop4 fuel (set_gzhead s g) t node = set_gzhead (build_tree_loop4 fuel s t node) g.
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s t node g; [reflexivity|].
  rewrite !gzsw1_b4_split. cbv zeta.
  rewrite gzsw_heap_get, gzsw1_b4a_gz, gzsw_heap_get, gzsw1_b4b_gz, gzsw1_b4c_gz, gzsw_ds_heap_len.
  destruct (Z.leb 2 (ds_heap_len _)); [apply IH|reflexivity].
Qed.
#[export] Hint Rewrite gzsw_build_tree_loop4 : gzsw.
Lemma gzsw_Dad : forall (s : deflate_state) (t : tree_id) (n : Z) (g : Z),
  Dad (set_gzhead s g) t n = (Dad s t n).
Proof. intros; cbv beta iota delta [Dad]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_Dad : gzsw.
Lemma gzsw_bl_count_get : forall (s : deflate_state) (i : Z) (g : Z),
  bl_count_get (set_gzhead s g) i = (bl_count_get s i).
Proof. intros; cbv beta iota delta [bl_count_get]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_bl_count_get : gzsw.
Lemma gzsw_bl_count_set : forall (s : deflate_state) (i : Z) (v : Z) (g : Z),
  bl_count_set (set_gzhead s g) i v = set_gzhead (bl_count_set s i v) g.
Proof. intros; cbv beta iota delta [bl_count_set]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_bl_count_set : gzsw.
Lemma gzsw_gen_bitlen_loop1 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (base : Z) (max_length : Z) (h : Z) (overflow : Z) (g : Z),
  gen_bitlen_loop1 fuel (set_gzhead s g) t max_code base max_length h overflow = gzP g (gen_bitlen_loop1 fuel s t max_code base max_length h overflow).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t max_code base max_length h overflow g; cbv beta iota delta [gen_bitlen_loop1]; fold gen_bitlen_loop1; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_gen_bitlen_loop1 : gzsw.
Lemma gzsw_gen_bitlen_find : forall (fuel : nat) (s : deflate_state) (bits : Z) (g : Z),
  gen_bitlen_find fuel (set_gzhead s g) bits = (gen_bitlen_find fuel s bits).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s bits g; cbv beta iota delta [gen_bitlen_find]; fold gen_bitlen_find; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_gen_bitlen_find : gzsw.
Lemma gzsw_gen_bitlen_loop2 : forall (fuel : nat) (s : deflate_state) (max_length : Z) (overflow : Z) (g : Z),
  gen_bitlen_loop2 fuel (set_gzhead s g) max_length overflow = set_gzhead (gen_bitlen_loop2 fuel s max_length overflow) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s max_length overflow g; cbv beta iota delta [gen_bitlen_loop2]; fold gen_bitlen_loop2; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_gen_bitlen_loop2 : gzsw.
Lemma gzsw_gen_bitlen_loop3i : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (bits : Z) (n : Z) (h : Z) (g : Z),
  gen_bitlen_loop3i fuel (set_gzhead s g) t max_code bits n h = gzP g (gen_bitlen_loop3i fuel s t max_code bits n h).
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t max_code bits n h g; cbv beta iota delta [gen_bitlen_loop3i]; fold gen_bitlen_loop3i; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_gen_bitlen_loop3i : gzsw.
Lemma gzsw_gen_bitlen_loop3 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (bits : Z) (h : Z) (g : Z),
  gen_bitlen_loop3 fuel (set_gzhead s g) t max_code bits h = set_gzhead (gen_bitlen_loop3 fuel s t max_code bits h) g.
Proof.
  intros fuel; induction fuel as [|fuel IH]; intros s t max_code bits h g; [reflexivity|].
  cbv beta iota delta [gen_bitlen_loop3]; fold gen_bitlen_loop3.
  destruct (negb (Z.eqb bits 0)); [|reflexivity]. cbv zeta.
  rewrite gzsw_bl_count_get, gzsw_gen_bitlen_loop3i.
  destruct (gen_bitlen_loop3i _ s t max_code bits (bl_count_get s bits) h) as [s1 h1].
  rewrite gzsw_gzP_pair. cbv beta iota. apply IH.
Qed.
#[export] Hint Rewrite gzsw_gen_bitlen_loop3 : gzsw.
Lemma gzsw_gen_bitlen : forall (s : deflate_state) (t : tree_id) (g : Z),
  gen_bitlen (set_gzhead s g) t = set_gzhead (gen_bitlen s t) g.
Proof.
  intros. cbv beta delta [gen_bitlen]. cbv zeta.
  rewrite gzsw_ds_bl_count, gzsw_set_bl_count, gzsw_ds_heap_max, gzsw_heap_get, gzsw_set_Len, gzsw_ds_heap_max,
    gzsw_max_code, gzsw_gen_bitlen_loop1.
  destruct (gen_bitlen_loop1 _ _ _ _ _ _ _ _) as [s1 ov]. rewrite gzsw_gzP_pair. cbv beta iota.
  destruct (Z.eqb ov 0); [reflexivity|]. rewrite gzsw_gen_bitlen_loop2, gzsw_gen_bitlen_loop3. reflexivity.
Qed.
#[export] Hint Rewrite gzsw_gen_bitlen : gzsw.
Lemma gzsw_gen_codes_loop2 : forall (fuel : nat) (s : deflate_state) (t : tree_id) (next_code : arr) (max_code : Z) (n : Z) (g : Z),
  gen_codes_loop2 fuel (set_gzhead s g) t next_code max_code n = set_gzhead (gen_codes_loop2 fuel s t next_code max_code n) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t next_code max_code n g; cbv beta iota delta [gen_codes_loop2]; fold gen_codes_loop2; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_gen_codes_loop2 : gzsw.
Lemma gzsw_gen_codes : forall (s : deflate_state) (t : tree_id) (max_code : Z) (g : Z),
  gen_codes (set_gzhead s g) t max_code = set_gzhead (gen_codes s t max_code) g.
Proof. intros; cbv beta iota delta [gen_codes]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_gen_codes : gzsw.
Lemma gzsw_set_max_code : forall (s : deflate_state) (t : tree_id) (v : Z) (g : Z),
  set_max_code (set_gzhead s g) t v = set_gzhead (set_max_code s t v) g.
Proof. intros; cbv beta iota delta [set_max_code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_set_max_code : gzsw.
(* build_tree (Trees.v) after its two pair loops, in two stages *)
Local Definition gzsw1_bt3 (s : deflate_state) (t : tree_id) (max_code : Z) : deflate_state :=
  let s := set_max_code s t max_code in
  let s := build_tree_loop3 (Z.to_nat (ds_heap_len s / 2)) s t (ds_heap_len s / 2) in
  build_tree_loop4 573%nat s t (sd_elems t).
Local Definition gzsw1_bt4 (s : deflate_state) (t : tree_id) (max_code : Z) : deflate_state :=
  let s := set_heap_max s (ds_heap_max s - 1) in
  let s := heap_set s (ds_heap_max s) (heap_get s SMALLEST) in
  let s := gen_bitlen s t in
  gen_codes s t max_code.

Lemma gzsw1_bt_split : forall s t,
  build_tree s t
  = let '(s, max_code) := build_tree_loop1 (Z.to_nat (sd_elems t)) (set_heap_max (set_heap_len s 0) HEAP_SIZE) t
                                           (sd_elems t) 0 (-1) in
    let '(s, max_code) := build_tree_loop2 2%nat s t max_code in
    gzsw1_bt4 (gzsw1_bt3 s t max_code) t max_code.
Proof. intros. cbv beta delta [build_tree gzsw1_bt3 gzsw1_bt4]. reflexivity. Qed.

Lemma gzsw1_bt3_gz : forall s t mc g, gzsw1_bt3 (set_gzhead s g) t mc = set_gzhead (gzsw1_bt3 s t mc) g.
Proof.
  intros. cbv beta delta [gzsw1_bt3]. rewrite gzsw_set_max_code.
  generalize (set_max_code s t mc); intro s1. cbv zeta.
  rewrite gzsw_ds_heap_len, gzsw_build_tree_loop3. apply gzsw_build_tree_loop4.
Qed.
Lemma gzsw1_bt4_gz : forall s t mc g, gzsw1_bt4 (set_gzhead s g) t mc = set_gzhead (gzsw1_bt4 s t mc) g.
Proof.
  intros. cbv beta delta [gzsw1_bt4]. cbv zeta. rewrite gzsw_ds_heap_max, gzsw_set_heap_max.
  generalize (set_heap_max s (ds_heap_max s - 1)); intro s1.
  rewrite gzsw_ds_heap_max, gzsw_heap_get, gzsw_heap_set, gzsw_gen_bitlen. apply gzsw_gen_codes.
Qed.

Lemma gzsw_build_tree : forall (s : deflate_state) (t : tree_id) (g : Z),
  build_tree (set_gzhead s g) t = set_gzhead (build_tree s t) g.
Proof.
  intros. rewrite !gzsw1_bt_split. rewrite gzsw_set_heap_len, gzsw_set_heap_max, gzsw_build_tree_loop1.
  destruct (build_tree_loop1 _ _ _ _ _ _) as [s1 mc1]. rewrite gzsw_gzP_pair. cbv beta iota.
  rewrite gzsw_build_tree_loop2. destruct (build_tree_loop2 _ s1 t mc1) as [s2 mc2]. rewrite gzsw_gzP_pair. cbv beta iota.
  rewrite gzsw1_bt3_gz. apply gzsw1_bt4_gz.
Qed.
#[export] Hint Rewrite gzsw_build_tree : gzsw.
Lemma gzsw_scan_tree_loop : forall (fuel : nat) (s : deflate_state) (t : tree_id) (max_code : Z) (n : Z) (prevlen : Z) (nextlen : Z) (count : Z) (max_count : Z) (min_count : Z) (g : Z),
  scan_tree_loop fuel (set_gzhead s g) t max_code n prevlen nextlen count max_count min_count = set_gzhead (scan_tree_loop fuel s t max_code n prevlen nextlen count max_count min_count) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s t max_code n prevlen nextlen count max_count min_count g; cbv beta iota delta [scan_tree_loop]; fold scan_tree_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_scan_tree_loop : gzsw.
Lemma gzsw_scan_tree : forall (s : deflate_state) (t : tree_id) (max_code : Z) (g : Z),
  scan_tree (set_gzhead s g) t max_code = set_gzhead (scan_tree s t max_code) g.
Proof. intros; cbv beta iota delta [scan_tree]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_scan_tree : gzsw.
Lemma gzsw_build_bl_tree : forall (s : deflate_state) (g : Z),
  build_bl_tree (set_gzhead s g) = gzP g (build_bl_tree s).
Proof. intros; cbv beta iota delta [build_bl_tree]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_build_bl_tree : gzsw.
Lemma gzsw_send_bits : forall (s : deflate_state) (value : Z) (length : Z) (g : Z),
  send_bits (set_gzhead s g) value length = set_gzhead (send_bits s value length) g.
Proof. intros; cbv beta iota delta [send_bits]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_bits : gzsw.
Lemma gzsw_send_code : forall (s : deflate_state) (c : Z) (tfc : arr) (tdl : arr) (g : Z),
  send_code (set_gzhead s g) c tfc tdl = set_gzhead (send_code s c tfc tdl) g.
Proof. intros; cbv beta iota delta [send_code]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_send_code : gzsw.
Lemma gzsw_sym_buf_get : forall (s : deflate_state) (i : Z) (g : Z),
  sym_buf_get (set_gzhead s g) i = (sym_buf_get s i).
Proof. intros; cbv beta iota delta [sym_buf_get]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_sym_buf_get : gzsw.
Lemma gzsw_compress_block_sym : forall (s : deflate_state) (lfc : arr) (ldl : arr) (dfc : arr) (ddl : arr) (sx : Z) (g : Z),
  compress_block_sym (set_gzhead s g) lfc ldl dfc ddl sx = gzP g (compress_block_sym s lfc ldl dfc ddl sx).
Proof. intros; cbv beta iota delta [compress_block_sym]; gzsolve3 g. Qed.
#[export] Hint Rewrite gzsw_compress_block_sym : gzsw.
Lemma gzsw_compress_block_loop : forall (fuel : nat) (s : deflate_state) (lfc : arr) (ldl : arr) (dfc : arr) (ddl : arr) (sx : Z) (g : Z),
  compress_block_loop fuel (set_gzhead s g) lfc ldl dfc ddl sx = set_gzhead (compress_block_loop fuel s lfc ldl dfc ddl sx) g.
Proof. intros fuel; induction fuel as [|fuel IH]; intros s lfc ldl dfc ddl sx g; cbv beta iota delta [compress_block_loop]; fold compress_block_loop; gzsolve3_ih g IH. Qed.
#[export] Hint Rewrite gzsw_compress_block_loop : gzsw.
