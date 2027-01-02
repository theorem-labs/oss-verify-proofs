(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import BitsModel BitsModel2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import SendModel CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import FillWinModel TreeModel ScanModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_FlushBlockModel () := KReplay.lz_vm "##E%I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!t4y7tree_id00!u|,7Numbers7BinNums1Z!sD/!u{$5Logic2eq00C!tfk5Trees@build_!te$loop4K!tH;1K!w~@1C56Stdlib6ZArith6BinInt1Z3lebK!ud?2!sD=8positive!sKI3C!w|x;ds_heap_len!wFr:pqdownheap!t$r8!u$$set!v2y7set_Dad!u+r9depth!u,}8set_Freq!t,y<set!yA%max!t1~!t1$!zLo!vC1SMALLEST!zQxget!#32<sub!}z~!w_'!tM<add!tMy4Freq!#;@;4bool!#8&s!|Z&getC!#7{68eq_ind_rC;!tEZ2E1?FlushBlockModel3FXG4Keep:k_!#4/'!t-~!{k$!t-w<k_!#7A,!u8~!zO$!t-z!#5C'!t-w;k_!#7S+!t/w9!u7%Dad!#?a@2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Section Keep.
Context {A : Type} (g : deflate_state -> A).

(* [comment removed for export] *)
Variables wb wi : bool.

Record keeps : Prop := {
  k_tree_fc : forall s t a, g (set_tree_fc s t a) = g s;
  k_tree_dl : forall s t a, g (set_tree_dl s t a) = g s;
  k_heap : forall s a, g (set_heap s a) = g s;
  k_heap_len : forall s v, g (set_heap_len s v) = g s;
  k_heap_max : forall s v, g (set_heap_max s v) = g s;
  k_depth : forall s a, g (set_depth s a) = g s;
  k_bl_count : forall s a, g (set_bl_count s a) = g s;
  k_max_code : forall s t v, g (set_max_code s t v) = g s;
  k_opt_len : forall s v, g (set_opt_len s v) = g s;
  k_static_len : forall s v, g (set_static_len s v) = g s;
  k_sym_next : wi = true -> forall s v, g (set_sym_next s v) = g s;
  k_matches : wi = true -> forall s v, g (set_matches s v) = g s;
  k_bi_buf : wb = true -> forall s v, g (set_bi_buf s v) = g s;
  k_bi_valid : wb = true -> forall s v, g (set_bi_valid s v) = g s;
  k_pending : wb = true -> forall s v, g (set_pending s v) = g s;
  k_pending_buf : wb = true -> forall s a, g (set_pending_buf s a) = g s }.

Hypothesis K : keeps.

Local Ltac kr := rewrite ?(k_tree_fc K), ?(k_tree_dl K), ?(k_heap K), ?(k_heap_len K), ?(k_heap_max K), ?(k_depth K),
  ?(k_bl_count K), ?(k_max_code K), ?(k_opt_len K), ?(k_static_len K), ?(k_sym_next K), ?(k_matches K),
  ?(k_bi_buf K), ?(k_bi_valid K), ?(k_pending K), ?(k_pending_buf K).

Lemma k_heap_set : forall s i v, g (heap_set s i v) = g s.
Proof. intros. unfold heap_set. apply (k_heap K). Qed.
Lemma k_depth_set : forall s i v, g (depth_set s i v) = g s.
Proof. intros. unfold depth_set. apply (k_depth K). Qed.
Lemma k_bl_count_set : forall s i v, g (bl_count_set s i v) = g s.
Proof. intros. unfold bl_count_set. apply (k_bl_count K). Qed.
Lemma k_set_Freq : forall s t n v, g (set_Freq s t n v) = g s.
Proof. intros. unfold set_Freq. apply (k_tree_fc K). Qed.
Lemma k_set_Len : forall s t n v, g (set_Len s t n v) = g s.
Proof. intros. unfold set_Len, set_Dad. apply (k_tree_dl K). Qed.
Lemma k_set_Dad : forall s t n v, g (set_Dad s t n v) = g s.
Proof. intros. unfold set_Dad. apply (k_tree_dl K). Qed.
Lemma k_put_byte (WB : wb = true) : forall s c, g (put_byte s c) = g s.
Proof. intros. unfold put_byte. rewrite (k_pending K WB), (k_pending_buf K WB). reflexivity. Qed.
Lemma k_put_short (WB : wb = true) : forall s w, g (put_short s w) = g s.
Proof. intros. unfold put_short. rewrite !(k_put_byte WB). reflexivity. Qed.
Lemma k_send_bits (WB : wb = true) : forall s v l, g (send_bits s v l) = g s.
Proof.
  intros. unfold send_bits. destruct (Buf_size - l <? ds_bi_valid s).
  - rewrite (k_bi_valid K WB), (k_bi_buf K WB), (k_put_short WB), (k_bi_buf K WB). reflexivity.
  - rewrite (k_bi_valid K WB), (k_bi_buf K WB). reflexivity.
Qed.
Lemma k_sbs_run (WB : wb = true) : forall cs s, g (sbs_run s cs) = g s.
Proof. induction cs as [|[v l] cs IH]; intros; [reflexivity|]. cbn. rewrite IH. apply (k_send_bits WB). Qed.
Lemma k_bi_windup (WB : wb = true) : forall s, g (bi_windup s) = g s.
Proof.
  intros. unfold bi_windup. rewrite (k_bi_valid K WB), (k_bi_buf K WB).
  destruct (8 <? ds_bi_valid s); [apply (k_put_short WB)|]. destruct (0 <? ds_bi_valid s); [apply (k_put_byte WB) | reflexivity].
Qed.
(* [comment removed for export] *)

Lemma k_pqdownheap : forall s t k, g (pqdownheap s t k) = g s.
Proof. intros. rewrite pqdownheap_shape. apply (k_heap K). Qed.

Lemma k_loop1 : forall f s t e n mc, g (fst (build_tree_loop1 f s t e n mc)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop1]; [reflexivity|].
  destruct (n <? e); [|reflexivity]. destruct (negb (Freq s t n =? 0)).
  - rewrite IH. rewrite k_depth_set, k_heap_set, (k_heap_len K). reflexivity.
  - rewrite IH. apply k_set_Len.
Qed.
Lemma k_loop2 : forall f s t mc, g (fst (build_tree_loop2 f s t mc)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop2]; [reflexivity|].
  destruct (ds_heap_len s <? 2); [|reflexivity].
  destruct (if mc <? 2 then (mc + 1, mc + 1) else (0, mc)) as [node mc'].
  rewrite IH. destruct (stree_has t); rewrite ?(k_static_len K), (k_opt_len K), k_depth_set, k_set_Freq, k_heap_set, (k_heap_len K); reflexivity.
Qed.
Lemma k_loop3 : forall f s t n, g (build_tree_loop3 f s t n) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [build_tree_loop3]; [reflexivity|].
  destruct (1 <=? n); [|reflexivity]. rewrite IH. apply k_pqdownheap.
Qed.
Lemma k_loop4 : forall f s t node, g (build_tree_loop4 f s t node) = g s.
Proof.
  ltac2:(KReplay.run1z (kr_t_FlushBlockModel ()) [] "##A_p%1p%2p'2g0000S10g000OQ!s-$10S11g002VS12g0046S13g004TS14p,1Ap,1gg004nS15f3f2f1f0O4O1p,1gf2O1O3i204nodepB1120i211t!s1$1i221s!s1$2S16i231fpB0123Q11Q12Q!t7$6NS17!t7'!sw$2Q!tH,Q15g006h!tF7e!ss$0!s+$1!s+$2Q10Q16!t,/7GS18g007dS19g008Bg008gS1:O1O1g009LS1;g00:nS1<g00<HS1=g00=`S1>Q1>g00?>S1?g00@WS1@Q!sD$B6S1AQ1=Q1AQ!s]$CYS1BQ1=f2g00E<S1Cg00F[S1Df2Q1;!uO%O3S1Eg00H3S1FQ1;Q1EO1Q19Q!t\$2O2f1Q1CO3S1GQ1Fg00HPS1HQ1G!sL1S1IQ1HQ1IO1Q!t-%CO2S1JO3S1KQ1F!sC$K!sZ3L!s=$L!sZ$Q1G!s[&MO3S1Nf1f0g00J2S1Og00JOS1PQ1Nf1Q1JO3Q!s3+MO3O2O4S1Qf0Q!sQ$KjS1RQ13Q!w+$LJS1SQ1QQ1MO2S1TQ!s4&JO2S1UO2Q1UQ1Tn010!s#$2010!tt/3!t2$f0O4!tH$f0O4Q1Cf0!s?%CO3!y4%R!s%$!y:-RQ11f0Q15f6Q1<!w]$>!s%$?Q!ww$Q!wr-Q!wm%4Q1CQ1Df4Q1;f4!wc'VQ!w^&V!w^23!w^&W!v}'W!v}3X!s=$X!wY%4!v|&YO3S1Z!sZ'Z!sZ3[!s=$[!wY&W!s[&\O3S1]f3f2Q1O!wB$]f3Q1Y!wO&!s3$\!wO'^!sL&!wJ&!w7$^Q1\O2S1_!s4'YO2S1`O2Q1`Q1_!wE>3Q1\f2O4!t>$f2!wE%!s?&!uv$af3Q1Of2!s\-4Q1a!sy1!}[&4O1O3!yn$McS1b!wu,!whI3!wh&3Q1;f!xh$S1cO3S1d!wk'd!vn/S1eO2S1f!{u%3S1g!w='g!sM1hO2S1i!s@$iO1S1j!t3&!wB$kO3S1l!s`'l!s`1mO2S1n!s@$nO1S1o!w}$g!sa&pO3S1qf!}z$!w}%qf2Q1k!w}&!s3$pO3O2S1rO4S1s!sO&!x$/sQ1pO2S1t!s4'kO2S1uO2Q1uQ1t!x$;S1vO3S1w!t1$f1O4S1x!tJ$!s2%yQ1Cf1O3S1z!v<+{O1S1|p,1A!|X&f0!w{,i241apB0124S1}Q!x&/zO1S1~Q!s<2yO1S20!s<3xO1S21!s<3wO1S22!s<3sO1S23!s<3qO1S24!s<3nO1S25!s<3lO1S26!s<3iO1S27!s<3gO1S28!s<3fO1S29!s<3dO1S2:!s<1f3O!uN%7!s8/O2Q2:g00NAS2;!z~&cO3O6Q29g00Oap,1KQ1dQ1e!s<%8g00QAS2<Q!zv+O6Q27g00RcS2=!sV%gQ1h!s?%6Q2;Q1iQ1j!yn$O6Q25Q!sM'lQ1m!s:%4!sM$nQ1o!z0%6Q23g00TCQ!z^'rO4O6Q22g00UcQ!zI%v!sP%1g00WDS2>Q!yf-O6Q20Q2>Q!yn-O6Q1~!t8$!yv'O6Q1|Q2<Q!y~+O6S2?!ve%5f5Q1{f2Q1Of!zy/2@O4O1f4!sC%2@!tT%?i251bn0112501!{V%pB2125!#>[3Xcf4O1!#>_Ii262IH!s2$6!#?r$f0O4!s0%o").
Qed.
Lemma k_gb1 : forall f s t mc b ml h ov, g (fst (gen_bitlen_loop1 f s t mc b ml h ov)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop1]; [reflexivity|].
  destruct (h <? HEAP_SIZE); [|reflexivity].
  destruct (if ml <? Len s t (Dad s t (heap_get s h)) + 1 then (ml, ov + 1) else (Len s t (Dad s t (heap_get s h)) + 1, ov)) as [bits ov'].
  destruct (mc <? heap_get s h).
  - rewrite IH. apply k_set_Len.
  - rewrite IH. destruct (stree_has t); rewrite ?(k_static_len K), (k_opt_len K), k_bl_count_set, k_set_Len; reflexivity.
Qed.
Lemma k_gb2 : forall f s ml ov, g (gen_bitlen_loop2 f s ml ov) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop2]; [reflexivity|].
  destruct (0 <? ov - 2); rewrite ?IH, !k_bl_count_set; reflexivity.
Qed.
Lemma k_gb3i : forall f s t mc bits n h, g (fst (gen_bitlen_loop3i f s t mc bits n h)) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop3i]; [reflexivity|].
  destruct (negb (n =? 0)); [|reflexivity]. destruct (mc <? heap_get s (h - 1)); [apply IH|].
  rewrite IH. destruct (negb (Len s t (heap_get s (h - 1)) =? bits)); [|reflexivity].
  rewrite k_set_Len, (k_opt_len K). reflexivity.
Qed.
Lemma k_gb3 : forall f s t mc bits h, g (gen_bitlen_loop3 f s t mc bits h) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_bitlen_loop3]; [reflexivity|].
  destruct (negb (bits =? 0)); [|reflexivity].
  destruct (gen_bitlen_loop3i 574 s t mc bits (bl_count_get s bits) h) as [s' h'] eqn:E.
  rewrite IH. pose proof (k_gb3i 574 s t mc bits (bl_count_get s bits) h) as H. rewrite E in H. exact H.
Qed.
Lemma k_gen_bitlen : forall s t, g (gen_bitlen s t) = g s.
Proof.
  intros. unfold gen_bitlen.
  destruct (gen_bitlen_loop1 573 _ t _ _ _ _ 0) as [s1 ov] eqn:E1.
  match type of E1 with gen_bitlen_loop1 ?f ?s0 ?t' ?mc ?b ?ml ?h ?o = _ => pose proof (k_gb1 f s0 t' mc b ml h o) as H1 end.
  rewrite E1 in H1. cbn [fst] in H1.
  destruct (ov =? 0).
  - rewrite H1. rewrite k_set_Len, (k_bl_count K). reflexivity.
  - rewrite k_gb3, k_gb2, H1, k_set_Len, (k_bl_count K). reflexivity.
Qed.
Lemma k_gc2 : forall f s t nc mc n, g (gen_codes_loop2 f s t nc mc n) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [gen_codes_loop2]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. destruct (Len s t n =? 0); [apply IH|].
  rewrite IH. unfold set_Code. apply k_set_Freq.
Qed.
Lemma k_gen_codes : forall s t mc, g (gen_codes s t mc) = g s.
Proof. intros. unfold gen_codes. apply k_gc2. Qed.

Lemma k_build_tree : forall s t, g (build_tree s t) = g s.
Proof.
  intros. unfold build_tree.
  destruct (build_tree_loop1 _ _ t _ 0 (-1)) as [s1 mc1] eqn:E1.
  destruct (build_tree_loop2 2 s1 t mc1) as [s2 mc] eqn:E2.
  rewrite k_gen_codes, k_gen_bitlen, k_heap_set, (k_heap_max K), k_loop4, k_loop3, (k_max_code K).
  pose proof (k_loop2 2 s1 t mc1) as H2. rewrite E2 in H2. cbn [fst] in H2. rewrite H2.
  match type of E1 with build_tree_loop1 ?f ?s0 _ ?e _ _ = _ => pose proof (k_loop1 f s0 t e 0 (-1)) as H1 end.
  rewrite E1 in H1. cbn [fst] in H1. rewrite H1. rewrite (k_heap_max K), (k_heap_len K). reflexivity.
Qed.

Lemma k_scan_loop : forall f s t mc n p q c mx mn, g (scan_tree_loop f s t mc n p q c mx mn) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [scan_tree_loop]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'].
  rewrite IH.
  repeat first [ rewrite k_set_Freq | match goal with |- g (if ?c then _ else _) = _ => destruct c end ]; reflexivity.
Qed.
Lemma k_scan_tree : forall s t mc, g (scan_tree s t mc) = g s.
Proof.
  intros. unfold scan_tree. destruct (if Len s t 0 =? 0 then (138, 3) else (7, 4)) as [mx mn].
  rewrite k_scan_loop. apply k_set_Len.
Qed.

Lemma k_send_rep (WB : wb = true) : forall k s c cnt, g (send_tree_rep k s c cnt) = g s.
Proof.
  induction k as [|k IH]; intros; cbn [send_tree_rep]; [reflexivity|].
  destruct (negb (cnt - 1 =? 0)); rewrite ?IH; unfold send_dcode; apply (k_send_bits WB).
Qed.
Lemma k_send_loop (WB : wb = true) : forall f s t mc n p q c mx mn, g (send_tree_loop f s t mc n p q c mx mn) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [send_tree_loop]; [reflexivity|].
  destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? Len s t (n + 1))); [apply IH|].
  destruct (tree_counts q (Len s t (n + 1))) as [mx' mn'] eqn:ET.
  rewrite IH.
  destruct (c + 1 <? mn); [apply (k_send_rep WB)|].
  destruct (negb (q =? 0)).
  - destruct (negb (q =? p)); cbv beta iota zeta; unfold send_dcode; rewrite !(k_send_bits WB); reflexivity.
  - destruct (c + 1 <=? 10); unfold send_dcode; rewrite !(k_send_bits WB); reflexivity.
Qed.
Lemma k_send_tree (WB : wb = true) : forall s t mc, g (send_tree s t mc) = g s.
Proof.
  intros. unfold send_tree. destruct (if Len s t 0 =? 0 then (138, 3) else (7, 4)) as [mx mn]. apply (k_send_loop WB).
Qed.

Lemma k_send_all_loop (WB : wb = true) : forall f s bc r, g (send_all_trees_loop f s bc r) = g s.
Proof.
  induction f as [|f IH]; intros; cbn [send_all_trees_loop]; [reflexivity|].
  destruct (r <? bc); [|reflexivity]. rewrite IH. apply (k_send_bits WB).
Qed.
Lemma k_send_all_trees (WB : wb = true) : forall s a b c, g (send_all_trees s a b c) = g s.
Proof. intros. unfold send_all_trees. rewrite !(k_send_tree WB), (k_send_all_loop WB), !(k_send_bits WB). reflexivity. Qed.

Lemma k_cb_loop (WB : wb = true) : forall f s lfc ldl dfc ddl sx, g (compress_block_loop f s lfc ldl dfc ddl sx) = g s.
Proof.
  induction f as [|f IH]; intros; [reflexivity|].
  rewrite cb_loop_S. cbv zeta.
  match goal with |- g (if ?c then _ else _) = _ => destruct c end; rewrite ?IH; apply (k_sbs_run WB).
Qed.
Lemma k_compress_block (WB : wb = true) : forall s lfc ldl dfc ddl, g (compress_block s lfc ldl dfc ddl) = g s.
Proof.
  intros. unfold compress_block, send_code. rewrite (k_send_bits WB).
  destruct (negb (ds_sym_next s =? 0)); [apply (k_cb_loop WB) | reflexivity].
Qed.

Lemma k_init_block (WI : wi = true) : forall s, g (init_block s) = g s.
Proof.
  intros. unfold init_block.
  rewrite (k_matches K WI), (k_sym_next K WI), (k_static_len K), (k_opt_len K), k_set_Freq.
  change (set_bl_tree_fc ?s ?a) with (set_tree_fc s TB a). rewrite (k_tree_fc K).
  change (set_dyn_dtree_fc ?s ?a) with (set_tree_fc s TD a). rewrite (k_tree_fc K).
  change (set_dyn_ltree_fc ?s ?a) with (set_tree_fc s TL a). apply (k_tree_fc K).
Qed.

(* [comment removed for export] *)
Lemma k_tr_stored_block (WB : wb = true) : forall s buf len last, g (tr_stored_block s buf len last) = g s.
Proof.
  intros. unfold tr_stored_block. rewrite (k_pending K WB).
  destruct (negb (len =? 0)); [destruct buf|]; rewrite ?(k_pending_buf K WB), !(k_put_short WB), (k_bi_windup WB), (k_send_bits WB); reflexivity.
Qed.
End Keep.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Local Ltac keeps_tac := constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma keeps_strm : keeps ds_strm true true.                 Proof. keeps_tac. Qed.
Lemma keeps_window : keeps ds_window true true.             Proof. keeps_tac. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition tfb_X0 (s : deflate_state) : deflate_state :=
  if (0 <? ds_level s) && (cs_data_type (ds_strm s) =? Z_UNKNOWN)
  then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s.

Lemma k_tr_flush_block : forall {A} (g : deflate_state -> A), keeps g true true ->
  forall s buf len last, g (tr_flush_block s buf len last) = g (tfb_X0 s).
Proof.
  intros A g K s buf len last. unfold tr_flush_block, tfb_X0.
  remember (if cs_data_type (ds_strm s) =? Z_UNKNOWN
            then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s) as s0 eqn:E0.
  cbv zeta.
  destruct (build_bl_tree (build_tree (build_tree s0 TL) TD)) as [s5 mb] eqn:E5.
  unfold build_bl_tree in E5. cbv zeta in E5. apply (f_equal fst) in E5. cbn [fst] in E5.
  assert (H5 : g s5 = g s0).
  { rewrite <- E5. rewrite (k_opt_len _ _ _ K), !(k_build_tree _ _ _ K), !(k_scan_tree _ _ _ K), !(k_build_tree _ _ _ K). reflexivity. }
  destruct (0 <? ds_level s); cbn [andb]; cbv beta iota.
  - match goal with |- g (if ?c then _ else _) = _ => destruct c end;
    rewrite ?(k_bi_windup _ _ _ K eq_refl), (k_init_block _ _ _ K eq_refl);
    match goal with |- g (if ?c then _ else _) = _ => destruct c end;
    try (match goal with |- g (if ?c then _ else _) = _ => destruct c end);
    rewrite ?(k_tr_stored_block _ _ _ K eq_refl), ?(k_compress_block _ _ _ K eq_refl), ?(k_send_all_trees _ _ _ K eq_refl), ?(k_send_bits _ _ _ K eq_refl), H5, E0; reflexivity.
  - subst s0.
    match goal with |- g (if ?c then _ else _) = _ => destruct c end;
    rewrite ?(k_bi_windup _ _ _ K eq_refl), (k_init_block _ _ _ K eq_refl);
    match goal with |- g (if ?c then _ else _) = _ => destruct c end;
    try (match goal with |- g (if ?c then _ else _) = _ => destruct c end);
    rewrite ?(k_tr_stored_block _ _ _ K eq_refl), ?(k_compress_block _ _ _ K eq_refl), ?(k_send_all_trees _ _ _ K eq_refl), ?(k_send_bits _ _ _ K eq_refl); reflexivity.
Qed.

Lemma set_strm_strm : forall s c, ds_strm (set_strm s c) = c.
Proof. intros s c. destruct s; reflexivity. Qed.

(* [comment removed for export] *)

Lemma set_strm_window : forall s c, ds_window (set_strm s c) = ds_window s.
Proof. intros s c. destruct s; reflexivity. Qed.

Lemma tr_flush_block_window : forall s buf len last, ds_window (tr_flush_block s buf len last) = ds_window s.
Proof.
  intros. rewrite (k_tr_flush_block ds_window keeps_window). unfold tfb_X0.
  destruct (_ && _); [apply set_strm_window | reflexivity].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint bl_calls (s : deflate_state) (r : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => []
  | S n' => (Len s TB (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) n'
  end.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition sat_calls (s : deflate_state) (lcodes dcodes blcodes : Z) : list (Z * Z) :=
  [(lcodes - 257, 5); (dcodes - 1, 5); (blcodes - 4, 4)] ++ bl_calls s 0 (Z.to_nat blcodes).

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition is_some (buf : option Z) : bool := match buf with Some _ => true | None => false end.

(* [comment removed for export] *)
Definition tfb_X5 (X0 : deflate_state) : deflate_state :=
  let X1 := build_tree X0 TL in
  let X2 := build_tree X1 TD in
  let X3 := scan_tree X2 TL (ds_l_max_code X2) in
  let X4 := scan_tree X3 TD (ds_d_max_code X3) in
  build_tree X4 TB.
Definition tfb_mb (X5 : deflate_state) : Z := build_bl_tree_loop 17%nat X5 18.
Definition tfb_X6 (X5 : deflate_state) (mb : Z) : deflate_state :=
  set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)).

(* [comment removed for export] *)
Definition tfb_branch (X6 : deflate_state) (buf : option Z) (len : Z) : Z :=
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb' := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  if (wrap64 (len + 4) <=? opt_lenb') && is_some buf then 2
  else if static_lenb =? opt_lenb' then 0 else 1.

(* [comment removed for export] *)
Definition tfb_emit (d : Z) (X6 : deflate_state) (mb : Z) (buf : option Z) (len last : Z) : deflate_state :=
  if d =? 2 then tr_stored_block X6 buf len last
  else if d =? 0 then
    compress_block (send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3) static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
  else
    let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
    let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
    compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s).

(* [comment removed for export] *)
Definition tfb_pre (s : deflate_state) (buf : option Z) (len last : Z) : deflate_state :=
  if 0 <? ds_level s then
    let X6 := tfb_X6 (tfb_X5 (tfb_X0 s)) (tfb_mb (tfb_X5 (tfb_X0 s))) in
    tfb_emit (tfb_branch X6 buf len) X6 (tfb_mb (tfb_X5 (tfb_X0 s))) buf len last
  else
    tfb_emit (if (wrap64 (len + 4) <=? wrap64 (len + 5)) && is_some buf then 2 else 0) s 0 buf len last.

Definition tfb_fin (last : Z) (pre : deflate_state) : deflate_state :=
  let s' := init_block pre in if negb (last =? 0) then bi_windup s' else s'.

End FXG.
Strategy expand [tfb_X0 tfb_X5 tfb_mb tfb_X6 tfb_branch tfb_emit tfb_pre tfb_fin is_some].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
