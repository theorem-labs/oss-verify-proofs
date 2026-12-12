(** * ZL2.RtMSpecASpendH — NR-b, part 2 (          ): the grant spend of the ASan harness program
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
      [RtPairA.rt_prog_g alA] (rt_fuzz_one at the ASan allocator).                ,              NEW.

    Each piece of RtMProg's harness, at [reff_g alA] / [rzc_g alA cu u2win], costs at most a stated number of grant
    bytes on every path ([costs gcost], ZL2.RtMSpecASpend).  The pieces that carry an inflate state also keep its
    window-bits invariant (pc-inflate's Z2WbAsk.WBQ), the one fact that bounds the window inflate asks for (1 to
    32768 bytes: a PRIMARY size, so no grant): [CW m P] is "costs 0, and every Ok leaf satisfies P". *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI Require Import IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop asan_agrees.ZL2.DhRt asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D5Compress2 asan_agrees.ZL2.I3Init asan_agrees.ZL2.I4bRun plain_halts.ZL2.RtMProg
  asan_agrees.ZL2.RtMSpec asan_agrees.ZL2.RtPairA asan_agrees.ZL2.RtMSpecA asan_agrees.ZL2.RtMSpecAPair asan_agrees.ZL2.RtMSpecASpend.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2WbAsk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] as RtMSpec / RtMSpecA *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairADrv.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.
(* kitfix4 alias stage: Module DRh := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt expanded *)
(* kitfix4 alias stage: Module ZJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI expanded *)
(* kitfix4 alias stage: Module WB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2WbAsk expanded *)

Section H.
Context {CE__ : Ceiling} {AR__ : AsanRes}.
Local Notation St := Prog.PState.
Local Notation MP := (@Monad.M St).
Local Notation C := (costs gcost (St := St)).
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation ee := (reff_g alA).
Local Notation zz := (rzc_g alA cu u2win).

(** ** 1. Cost 0 with an invariant on the Ok leaves *)
Definition CW {A} (m : MP A) (P : A -> Prop) : Prop := C m 0 /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall P m.

Lemma CW_bind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (m : MP A) (f : A -> MP B),
  CW m P -> (forall a, P a -> CW (f a) Q) -> CW (Monad.mbind m f) Q.
Proof.
  intros A B P Q m f [H1 H2] F. split.
  - eapply (costs_mono _ _ (0 + 0)); [lia|].
    apply (costs_bind_all gcost P); [lia| lia| exact H1| exact H2| intros a Ha; exact (proj1 (F a Ha))].
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_bind P); [exact H2| intros a Ha; exact (proj2 (F a Ha))].
Qed.

Lemma CW_ret : forall {A} (P : A -> Prop) (a : A), P a -> CW (Monad.mret a) P.
Proof. intros A P a H. split; [apply costs_ret| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_ret; exact H]. Qed.

Lemma CW_unr : forall {A} (P : A -> Prop), CW (Monad.munr (A := A)) P.
Proof. intros A P. split; [apply costs_unr| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_unr]. Qed.

Lemma CW_mono : forall {A} (P Q : A -> Prop) (m : MP A), (forall a, P a -> Q a) -> CW m P -> CW m Q.
Proof. intros A P Q m PQ [H1 H2]. split; [exact H1| exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_mono P Q m PQ H2)]. Qed.

Lemma CW_of_C : forall {A} (m : MP A), C m 0 -> CW m (fun _ => True).
Proof. intros A m H. split; [exact H| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_true]. Qed.

Lemma C_sys0 : forall {A} n (dec : resp -> option A), gcost n = 0 -> C (Monad.msys n dec) 0.
Proof. intros A n dec H. eapply costs_mono; [| apply costs_sys]. rewrite H. lia. Qed.

(** ** 2. The effect record: malloc costs its grant, everything else nothing *)
Lemma a_dcost_le : forall n, 0 <= n -> a_dcost n <= n + (12400 + KG).
Proof.
  intros n Hn. unfold a_dcost. destruct (a_from_primary n); [lia|].
  unfold a_smsz, a_pg_up, a_needed, a_rounded, a_rz_size.
  assert (Hr : 16 * 2 ^ a_rz_log n <= 2048).
  { unfold a_rz_log. repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; lia. }
  assert (Hr0 : 0 <= 16 * 2 ^ a_rz_log n) by (apply Z.mul_nonneg_nonneg; [lia| apply Z.pow_nonneg; lia]).
  set (m := Z.max (Z.max n 1) 8). assert (Hm : 8 <= m <= n + 8) by (subst m; lia).
  pose proof (Z.div_mod (m + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (m + 7) 8 ltac:(lia)).
  set (x := 8 * ((m + 7) / 8) + 16 * 2 ^ a_rz_log n + 16 * 2 ^ a_rz_log n).
  pose proof (Z.div_mod (x + 4095) 4096 ltac:(lia)). pose proof (Z.mod_pos_bound (x + 4095) 4096 ltac:(lia)).
  subst x. lia.
Qed.

Lemma a_dcost_primary : forall n, a_from_primary n = true -> a_dcost n = 0.
Proof. intros n H. unfold a_dcost. rewrite H. reflexivity. Qed.

Lemma C_e_malloc : forall n, C (e_malloc ee n) (a_dcost n).
Proof. intros n. exact (C_gm n). Qed.

Lemma C_e_free : forall p, C (e_free ee p) 0.
Proof. intros p. exact (C_gf p). Qed.

Lemma C_e_open : forall name, C (e_open ee name) 0.
Proof.
  intros name. cbn [reff_g e_open]. unfold s_open. apply C_bind0; [apply C_sys0; reflexivity|].
  intros a. apply costs_ret.
Qed.

Lemma C_e_read : forall fd b w, C (e_read ee fd b w) 0.
Proof.
  intros fd b w. cbn [reff_g e_read]. unfold s_read. apply C_bind0; [apply C_sys0; reflexivity|].
  intros a. apply costs_ret.
Qed.

Lemma C_e_close : forall fd, C (e_close ee fd) 0.
Proof.
  intros fd. cbn [reff_g e_close]. unfold s_close. apply C_bind0; [apply C_sys0; reflexivity|].
  intros a. apply costs_ret.
Qed.

(**         (               (c)): the v6 file pass's fstat and getcwd cost nothing (a picked buffer, then an
    observable node, priced 0 by [gcost]) *)
Lemma C_e_fstat : forall fd, C (e_fstat ee fd) 0.
Proof.
  intros fd. cbn [reff_g e_fstat]. unfold s_fstat. apply C_bind0; [apply costs_pick| intros kb].
  apply C_bind0; [apply C_sys0; reflexivity|]. intros a. apply costs_ret.
Qed.

Lemma C_e_getcwd : C (e_getcwd ee) 0.
Proof.
  cbn [reff_g e_getcwd]. unfold s_getcwd. apply C_bind0; [apply costs_pick| intros kb].
  apply C_bind0; [apply C_sys0; reflexivity|]. intros a. apply costs_ret.
Qed.

(** ** 3. The zlib calls *)
Definition WQ (i : istate gptr) : Prop := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2WbAsk.WBQ (ii_x i).

Lemma primary_small : forall n, 0 <= n <= 63000 -> a_from_primary n = true.
Proof.
  intros n Hn. unfold a_from_primary, a_needed, a_rounded, a_rz_size. apply Z.leb_le.
  assert (Hr : 16 * 2 ^ a_rz_log n <= 2048).
  { unfold a_rz_log. repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; lia. }
  set (m := Z.max (Z.max n 1) 8). assert (Hm : 8 <= m <= n + 8) by (subst m; lia).
  pose proof (Z.div_mod (m + 7) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (m + 7) 8 ltac:(lia)). lia.
Qed.

Lemma C_zalloc : forall n, C (zalloc_g alA n) (a_dcost (if n =? 0 then 1 else n)).
Proof.
  intros n. unfold zalloc_g. eapply (costs_mono _ _ (a_dcost (if n =? 0 then 1 else n) + 0)); [lia|].
  apply costs_bind; [apply a_dcost_nn| lia| apply C_gm|]. intros p. destruct p; [apply costs_ret| apply costs_unr].
Qed.

Lemma C_zalloc_small : forall n, 0 <= n <= 63000 -> C (zalloc_g alA n) 0.
Proof.
  intros n Hn. eapply costs_mono; [| apply C_zalloc]. rewrite a_dcost_primary; [lia|].
  apply primary_small. destruct (Z.eqb_spec n 0); lia.
Qed.

Lemma C_zcalloc : forall n, C (zcalloc_g alA n) (a_dcost n).
Proof. intros n. exact (C_gm n). Qed.

Lemma CW_icall : forall i inb ao fl, WQ i ->
  CW (zc_icall zz i inb ao fl) (fun r => WQ (snd (fst (fst r)))).
Proof.
  intros i inb ao fl HW. cbn [rzc_g zc_icall].
  destruct (iask i inb ao fl) as [n|] eqn:A.
  - assert (A' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.iaskJ i inb ao fl = Some n) by exact A.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ask_boundJ i inb ao fl n HW A') as Hn.
    apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_zalloc_small; lia|]. intros w _.
    apply (CW_bind (fun _ => True)); [apply CW_of_C; apply costs_pick|]. intros wj _.
    apply CW_ret. change (WQ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_stJ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_atJ i inb ao (Some (w, wj)) fl))).
    unfold WQ. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_atJ_st. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.zstep_wbq_grant. exact HW.
  - assert (A' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.iaskJ i inb ao fl = None) by exact A.
    apply CW_ret. change (WQ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_stJ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_atJ i inb ao None fl))).
    unfold WQ. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.ic_atJ_st. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.zstep_wbq_noask; [exact A'| exact HW].
Qed.

Lemma C_dcall : forall st inb room fl, C (zc_dcall zz st inb room fl) 0.
Proof.
  intros st inb room fl. cbn [rzc_g zc_dcall].
  (* [14] zlib 1.4 (              ): rzc_specA's deflate call is the 1.4 one (RtMSpecA l.250) *)
  destruct (D4d14.rt_dcall14 RtDeflate14.deflate (snd st) inb room fl) as [[[rc s'] used] outb]. apply costs_ret.
Qed.

Lemma C_dfree : forall b, C (dfree_g alA b) 0.
Proof.
  intros [[[[b0 b1] b2] b3] b4]. unfold dfree_g.
  repeat (apply C_bind0; [apply C_gf| intros _]). apply C_gf.
Qed.

Lemma C_dend : forall st, C (zc_dend zz st) 0.
Proof.
  intros st. cbn [rzc_g zc_dend]. apply C_bind0; [| intros _; apply costs_ret].
  destruct (fst st); [apply C_dfree| apply costs_ret].
Qed.

Lemma C_try_free : forall p, C (try_free_g alA p) 0.
Proof. intros [p|]; unfold try_free_g; [apply C_gf| apply costs_ret]. Qed.

Lemma C_iend : forall i, C (zc_iend zz i) 0.
Proof.
  intros i. cbn [rzc_g zc_iend]. apply C_bind0; [apply C_try_free| intros _].
  apply C_bind0; [apply C_gf| intros _; apply costs_ret].
Qed.

Lemma CW_iinit : forall iwb, CW (zc_iinit zz iwb) (fun r => fst r = RZ_OK -> WQ (snd r)).
Proof.
  intros iwb. cbn [rzc_g zc_iinit].
  apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_zalloc_small; unfold SIZEOF_inflate_state; lia|].
  intros p _. apply (CW_bind (fun _ => True)); [apply CW_of_C; apply costs_pick|]. intros j _.
  destruct (iwb_okb iwb) eqn:E.
  - apply CW_ret. intros _. unfold WQ. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.wbq_iW. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.Z2JunkRI.iwb_okbJ_ok. exact E.
  - apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_gf|]. intros _ _.
    apply CW_ret. cbn [fst]. intros H. discriminate H.
Qed.

(** a bind at a stated total *)
Lemma C_bindl : forall {A B} (m : MP A) (f : A -> MP B) D1 D2 D, 0 <= D1 -> 0 <= D2 -> D1 + D2 <= D ->
  C m D1 -> (forall a, C (f a) D2) -> C (Monad.mbind m f) D.
Proof.
  intros A B m f D1 D2 D N1 N2 HD H F. eapply costs_mono; [exact HD|]. apply costs_bind; assumption.
Qed.

(** zero-cost programs built from rets, unr, frees, ifs and matches *)
Ltac cz := repeat first
  [ apply costs_ret | apply costs_unr | apply C_gf | apply C_try_free | apply C_dfree | apply costs_pick
  | apply C_bind0; [cz| intros ?; cz]
  | match goal with |- costs _ (match ?x with _ => _ end) _ => destruct x end
  | match goal with |- costs _ (if ?b then _ else _) _ => destruct b end ].

Lemma C_zalloc_le : forall n, 1 <= n -> C (zalloc_g alA n) (n + (12400 + KG)).
Proof.
  intros n Hn. eapply costs_mono; [| apply C_zalloc].
  replace (if n =? 0 then 1 else n) with n by (destruct (Z.eqb_spec n 0); lia). apply a_dcost_le. lia.
Qed.

Lemma C_zcalloc_le : forall n, 1 <= n -> C (zcalloc_g alA n) (n + (12400 + KG)).
Proof. intros n Hn. eapply costs_mono; [| apply C_zcalloc]. apply a_dcost_le. lia. Qed.

Definition DINITB : Z := 2 ^ 19 + 4 * KG.

Lemma C_dalloc : forall wb ml, 9 <= wb9 wb <= 15 -> 1 <= ml <= 9 -> C (dalloc_g alA wb ml) DINITB.
Proof.
  intros wb ml Hw Hm. unfold dalloc_g, dsizes. cbv zeta iota beta.
  assert (W1 : 2 ^ 9 <= 2 ^ wb9 wb <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (M1 : 2 ^ 8 <= 2 ^ (ml + 7) <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (M2 : 2 ^ 7 <= 2 ^ (ml + 6) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  unfold DINITB, SIZEOF_deflate_state.
  (* 1.4 world carry: reloc_lits had moved these four COST budgets as if addresses (       ->       ,        ->
           ,        ->       ,        ->       ); they are sums of block costs, so their 1.3.1 values stand *)
  apply (C_bindl _ _ 0 (442816 + 4 * KG)); [lia| lia| lia| apply C_zalloc_small; lia|]. intros b0.
  apply (C_bindl _ _ (2 * 2 ^ wb9 wb + (12400 + KG)) (364880 + 3 * KG)); [lia| lia| lia| apply C_zalloc_le; lia|]. intros b1.
  apply (C_bindl _ _ (2 * 2 ^ wb9 wb + (12400 + KG)) (286944 + 2 * KG)); [lia| lia| lia| apply C_zalloc_le; lia|]. intros b2.
  apply (C_bindl _ _ (2 * 2 ^ (ml + 7) + (12400 + KG)) (143472 + KG)); [lia| lia| lia| apply C_zalloc_le; lia|]. intros b3.
  apply (C_bindl _ _ (4 * 2 ^ (ml + 6) + (12400 + KG)) 0); [lia| lia| lia| apply C_zalloc_le; lia|]. intros b4.
  apply costs_ret.
Qed.

Lemma C_dinit : forall lv wb ml stg, 9 <= wb9 wb <= 15 -> 1 <= ml <= 9 -> C (zc_dinit zz lv wb ml stg) DINITB.
Proof.
  intros lv wb ml stg Hw Hm. cbn [rzc_g zc_dinit]. cbv zeta.
  destruct (fst (rt_dinit lv wb ml stg) =? RZ_OK).
  - apply (C_bindl _ _ DINITB 0); [unfold DINITB; lia| lia| lia| apply C_dalloc; assumption| intros; apply costs_ret].
  - eapply costs_mono; [| apply costs_ret]. unfold DINITB. lia.
Qed.

Definition COMP2B : Z := 2 ^ 19 + 4 * KG.

Lemma C_compress2 : forall src room lv, C (zc_compress2 zz src room lv) COMP2B.
Proof.
  intros src room lv. cbn [rzc_g zc_compress2]. unfold COMP2B.
  destruct (negb (lv =? -1) && ((lv <? 0) || (9 <? lv))); [eapply costs_mono; [| apply costs_ret]; lia|].
  apply (C_bindl _ _ 0 (4 * (65536 + (12400 + KG)))); [lia| lia| lia| |].
  { eapply costs_mono; [| apply C_zcalloc]. rewrite a_dcost_primary; [lia| apply primary_small].
    unfold SIZEOF_deflate_state; lia. }
  intros b0. destruct b0 as [p0|]; [| eapply costs_mono; [| apply costs_ret]; lia].
  change (dsizes 15 8) with (5968, 65536, 65536, 65536, 65536). cbv zeta iota beta.
  apply (C_bindl _ _ (65536 + (12400 + KG)) (3 * (65536 + (12400 + KG)))); [lia| lia| lia| apply C_zcalloc_le; lia|]. intros b1.
  apply (C_bindl _ _ (65536 + (12400 + KG)) (2 * (65536 + (12400 + KG)))); [lia| lia| lia| apply C_zcalloc_le; lia|]. intros b2.
  apply (C_bindl _ _ (65536 + (12400 + KG)) (65536 + (12400 + KG))); [lia| lia| lia| apply C_zcalloc_le; lia|]. intros b3.
  apply (C_bindl _ _ (65536 + (12400 + KG)) 0); [lia| lia| lia| apply C_zcalloc_le; lia|]. intros b4.
  destruct b1 as [p1|]; destruct b2 as [p2|]; destruct b3 as [p3|]; destruct b4 as [p4|]; cbv iota beta; cz.
Qed.

Lemma C_uncompress2 : forall src room, C (zc_uncompress2 zz src room) 0.
Proof.
  intros src room. cbn [rzc_g zc_uncompress2].
  apply C_bind0.
  { eapply costs_mono; [| apply C_zcalloc]. rewrite a_dcost_primary; [lia| apply primary_small].
    unfold SIZEOF_inflate_state; lia. }
  intros s0. destruct s0 as [ps|]; [| apply costs_ret].
  destruct (u2win src room); [| cz].
  apply C_bind0; [| intros w; cz].
  eapply costs_mono; [| apply C_zcalloc]. rewrite a_dcost_primary; [lia| apply primary_small; lia].
Qed.

(** ** 4. The harness's pieces (RtMProg at reff_g alA / rzc_g alA cu u2win) *)
Ltac dif_cw := match goal with |- CW (if ?b then _ else _) _ => destruct b end.
Definition WR (r : mrun zz) : Prop := WQ (m_is zz r).

Lemma C_mchk : forall r a b c, C (mchk ee r a b c) 0.
Proof. intros r a b c. unfold mchk. cbn [reff_g e_ret e_abort]. cz. Qed.

Lemma CW_mchk : forall r a b c, CW (mchk ee r a b c) (fun _ => True).
Proof. intros. apply CW_of_C. apply C_mchk. Qed.

Lemma C_xmalloc : forall n, 0 <= n -> C (xmalloc ee n) (n + (12401 + KG)).
Proof.
  intros n Hn. unfold xmalloc. cbn [reff_g e_bind e_malloc e_ret e_abort].
  apply (C_bindl _ _ (a_dcost (if n =? 0 then 1 else n)) 0); [apply a_dcost_nn| lia| | apply C_gm| intros p; cz].
  pose proof (a_dcost_le (if n =? 0 then 1 else n)). destruct (Z.eqb_spec n 0); lia.
Qed.

Lemma CW_mexpect_file : forall fuel r q, WR r -> CW (mexpect_file ee zz fuel r q) (fun p => WR (snd p)).
Proof.
  intros fuel. induction fuel as [|fuel IH]; intros r q HR; cbn [mexpect_file reff_g e_bind e_ret e_abort e_unr].
  - apply CW_unr.
  - destruct q as [|x q']; [apply CW_ret; exact HR|].
    destruct (m_es zz r) as [exp off|fd eb buf]; [apply CW_ret; exact HR|].
    destruct buf as [|y buf'].
    + apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_e_read|]. intros got _.
      destruct got as [bs|]; [| apply CW_ret; exact HR].
      destruct (rlen bs =? 0); [apply CW_unr| apply IH; exact HR].
    + destruct (leqb _ _); [apply IH; exact HR| apply CW_unr].
Qed.

Lemma CW_mexpect : forall fuel r q, WR r -> CW (mexpect ee zz fuel r q) (fun p => WR (snd p)).
Proof.
  intros fuel r q HR. unfold mexpect. cbn [reff_g e_ret e_abort].
  destruct (m_es zz r) as [exp off|fd eb buf]; [| apply CW_mexpect_file; exact HR].
  destruct (_ <? _); [apply CW_unr|]. destruct (leqb _ _); [apply CW_ret; exact HR| apply CW_unr].
Qed.

Lemma CW_minflate_call : forall pl fuel r, WR r ->
  CW (minflate_call ee zz pl fuel r) (fun p => WR (snd p)).
Proof.
  intros pl fuel r HR. unfold minflate_call. cbn [reff_g e_bind e_ret].
  apply (CW_bind (fun x => WQ (snd (fst (fst x))))); [apply CW_icall; exact HR|].
  intros [[[rc is1] used] outb] H1. cbn in H1.
  apply (CW_bind (fun _ => True)); [apply CW_mchk|]. intros _ _.
  apply (CW_bind (fun p => WR (snd p))); [apply CW_mexpect; exact H1|].
  intros [go r2] H2. apply CW_ret. exact H2.
Qed.

Lemma CW_minflate_feed : forall pl fuel r rest stall last, WR r ->
  CW (minflate_feed ee zz pl fuel r rest stall last) (fun p => WR (snd p)).
Proof.
  intros pl fuel. induction fuel as [|fuel IH]; intros r rest stall last HR;
    cbn [minflate_feed reff_g e_bind e_ret e_abort e_unr].
  - apply CW_unr.
  - destruct (m_iin zz r); destruct rest; cbv zeta iota beta.
    all: dif_cw; [apply CW_ret; exact HR|].
    all: dif_cw; [apply CW_unr|].
    all: apply (CW_bind (fun p => WR (snd p))); [apply CW_minflate_call; exact HR|].
    all: intros [[go moved] r'] H'; cbn [snd] in H'.
    all: dif_cw; [apply CW_ret; exact H'|].
    all: dif_cw; [apply CW_unr| apply IH; exact H'].
Qed.

Lemma CW_minflate_drain : forall pl fuel r stall, WR r ->
  CW (minflate_drain ee zz pl fuel r stall) (fun p => WR (snd p)).
Proof.
  intros pl fuel. induction fuel as [|fuel IH]; intros r stall HR;
    cbn [minflate_drain reff_g e_bind e_ret e_abort e_unr].
  - apply CW_unr.
  - dif_cw.
    + dif_cw; [apply CW_unr|].
      apply (CW_bind (fun p => WR (snd p))); [apply CW_minflate_call; exact HR|].
      intros [[go moved] r'] H'; cbn [snd] in H'.
      dif_cw; [apply CW_ret; exact H'|].
      dif_cw; [apply CW_unr| apply IH; exact H'].
    + dif_cw; [apply CW_ret; exact HR| apply CW_unr].
Qed.

Lemma CW_mdloop : forall pl fuel r fl room stall, WR r ->
  CW (mdloop ee zz pl fuel r fl room stall) (fun p => WR (snd p)).
Proof.
  intros pl fuel. induction fuel as [|fuel IH]; intros r fl room stall HR;
    cbn [mdloop reff_g e_bind e_ret e_abort e_unr].
  - apply CW_unr.
  - apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_dcall|].
    intros [[[rc ds1] used] made] _.
    apply (CW_bind (fun _ => True)); [apply CW_mchk|]. intros _ _. cbv zeta.
    apply (CW_bind (fun p => WR (snd p))); [apply CW_minflate_feed; exact HR|].
    intros [go r2] H2; cbn [snd] in H2.
    dif_cw; [apply CW_ret; exact H2|].
    dif_cw; [apply CW_ret; exact H2|].
    dif_cw; [apply CW_ret; exact H2|].
    dif_cw; [apply CW_unr| apply IH; exact H2].
Qed.

Lemma CW_mdeflate_step : forall pl fuel r p fl room, WR r ->
  CW (mdeflate_step ee zz pl fuel r p fl room) (fun q => WR (snd q)).
Proof.
  intros pl fuel r p fl room HR. unfold mdeflate_step. cbn [reff_g e_bind e_ret].
  apply (CW_bind (fun q => WR (snd q))); [apply CW_mdloop; exact HR|].
  intros [x r'] H'; cbn [snd] in H'.
  destruct x; [apply CW_ret; exact H'| apply CW_ret; exact H'|].
  dif_cw; [apply CW_minflate_drain; exact H'| apply CW_ret; exact H'].
Qed.

Lemma C_mstream_done : forall r total, C (mstream_done ee zz r total) 0.
Proof. intros r total. unfold mstream_done. cbn [reff_g e_ret e_abort]. cz. Qed.

Lemma C_mrun_end : forall r fin, C (mrun_end ee zz r fin) 0.
Proof.
  intros r fin. unfold mrun_end. cbn [reff_g e_bind e_ret e_abort e_free].
  apply C_bind0; [apply C_dend| intros dret].
  apply C_bind0; [destruct fin; apply C_mchk| intros _].
  apply C_bind0; [apply C_iend| intros iret].
  apply C_bind0; [apply C_mchk| intros _].
  apply C_bind0; [apply C_gf| intros _; apply C_gf].
Qed.

(** the plan's deflate settings (RtLoop.settings_decode): windowBits 9 to 15 after wb9, memLevel 1 to 9 *)
Definition PLB (pl : rt_plan) : Prop := 9 <= wb9 (s_wbits (p_set pl)) <= 15 /\ 1 <= s_mem (p_set pl) <= 9.

Lemma settings_b : forall c, 9 <= wb9 (s_wbits (fst (settings_decode c))) <= 15 /\ 1 <= s_mem (fst (settings_decode c)) <= 9.
Proof.
  intros c. unfold settings_decode.
  destruct (rd8 c) as [b0 c1]. destruct (rd8 c1) as [b1 c2]. destruct (rd8 c2) as [b2 c3].
  destruct (rd8 c3) as [b3 c4]. destruct (rd8 c4) as [b4 c5]. destruct (rd8 c5) as [b5 c6].
  cbv zeta. cbn [fst s_wbits s_mem]. pose proof (Z.mod_pos_bound b4 9 ltac:(lia)).
  split; [| lia]. unfold wbits_of, window_of, wb9.
  pose proof (Z.mod_pos_bound b2 3 ltac:(lia)) as F. pose proof (Z.mod_pos_bound b3 8 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 7 ltac:(lia)).
  destruct (Z.eqb_spec (b2 mod 3) 1) as [E1|E1]; [| destruct (Z.eqb_spec (b2 mod 3) 2) as [E2|E2]];
    destruct (Z.eqb_spec (b2 mod 3) 0) as [E0|E0]; try lia;
    repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end;
    repeat match goal with H : (_ =? _) = _ |- _ => first [apply Z.eqb_eq in H| apply Z.eqb_neq in H] end;
    repeat match goal with H : (_ <? _) = _ |- _ => first [apply Z.ltb_lt in H| apply Z.ltb_ge in H] end; lia.
Qed.

Lemma plan_b : forall d, PLB (fst (plan_decode d)).
Proof.
  intros d. unfold PLB, plan_decode.
  pose proof (settings_b d) as H. destruct (settings_decode d) as [s c1]. cbn [fst] in H.
  repeat match goal with |- context [let '(_, _) := ?x in _] => destruct x end. cbn. exact H.
Qed.

(** ** 5. A stated cost with an invariant *)
Definition CD {A} (m : MP A) (D : Z) (P : A -> Prop) : Prop := C m D /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall P m.

Lemma CD_bind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (m : MP A) (f : A -> MP B) D1 D2 D,
  0 <= D1 -> 0 <= D2 -> D1 + D2 <= D -> CD m D1 P -> (forall a, P a -> CD (f a) D2 Q) -> CD (Monad.mbind m f) D Q.
Proof.
  intros A B P Q m f D1 D2 D N1 N2 HD [H1 H2] F. split.
  - eapply costs_mono; [exact HD|].
    apply (costs_bind_all gcost P); [lia| lia| exact H1| exact H2| intros a Ha; exact (proj1 (F a Ha))].
  - apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_bind P); [exact H2| intros a Ha; exact (proj2 (F a Ha))].
Qed.

Lemma CD_of_CW : forall {A} (m : MP A) P, CW m P -> CD m 0 P.
Proof. intros A m P H. exact H. Qed.

Lemma CD_of_C : forall {A} (m : MP A) D, C m D -> CD m D (fun _ => True).
Proof. intros A m D H. split; [exact H| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_true]. Qed.

Lemma CD_mono : forall {A} (m : MP A) D D' (P : A -> Prop), D <= D' -> CD m D P -> CD m D' P.
Proof. intros A m D D' P HD [H1 H2]. split; [eapply costs_mono; [exact HD| exact H1]| exact H2]. Qed.

Lemma CD_ret : forall {A} (P : A -> Prop) (a : A) D, 0 <= D -> P a -> CD (Monad.mret a) D P.
Proof. intros A P a D HD H. apply (CD_mono _ 0); [exact HD| apply CW_ret; exact H]. Qed.

Lemma CD_mchk : forall r a b c, CD (mchk ee r a b c) 0 (fun _ => r = a \/ r = b \/ r = c).
Proof.
  intros r a b c. split; [apply C_mchk|]. unfold mchk. cbn [reff_g e_ret e_abort].
  destruct ((r =? a) || (r =? b) || (r =? c)) eqn:E; [| apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_unr].
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_ret. apply orb_true_iff in E. destruct E as [E|E]; [apply orb_true_iff in E; destruct E as [E|E]|];
    apply Z.eqb_eq in E; auto.
Qed.

Definition RINITB : Z := 2 ^ 20 + 6 * KG.

Lemma CD_mrun_init : forall pl, PLB pl -> CD (mrun_init ee zz pl) RINITB WR.
Proof.
  intros pl [Hw Hm]. unfold mrun_init. cbn [reff_g e_bind e_ret]. cbv zeta. unfold RINITB.
  apply (CD_bind (fun _ => True) _ _ _ DINITB (2 * (65536 + (12401 + KG)))); [unfold DINITB; lia| lia| unfold DINITB; lia|
    apply CD_of_C; apply C_dinit; assumption|].
  intros [dret ds0] _.
  apply (CD_bind (fun _ => True) _ _ _ 0 (2 * (65536 + (12401 + KG)))); [lia| lia| lia| apply CD_of_C; apply C_mchk|].
  intros _ _.
  apply (CD_bind (fun x => fst x = RZ_OK -> WQ (snd x)) _ _ _ 0 (2 * (65536 + (12401 + KG)))); [lia| lia| lia|
    apply CD_of_CW; apply CW_iinit|].
  intros [iret is0] HI. cbn [fst snd] in HI.
  apply (CD_bind (fun _ => iret = RZ_OK \/ iret = RZ_OK \/ iret = RZ_OK) _ _ _ 0 (2 * (65536 + (12401 + KG))));
    [lia| lia| lia| apply CD_mchk|].
  intros _ HK. assert (HW : WQ is0) by (apply HI; destruct HK as [K|[K|K]]; exact K).
  apply (CD_bind (fun _ => True) _ _ _ (65536 + (12401 + KG)) (65536 + (12401 + KG))); [lia| lia| lia|
    apply CD_of_C; apply C_xmalloc; unfold RT_PIECE_MAX; lia|].
  intros cb _.
  apply (CD_bind (fun _ => True) _ _ _ (65536 + (12401 + KG)) 0); [lia| lia| lia|
    apply CD_of_C; apply C_xmalloc; unfold RT_PIECE_MAX; lia|].
  intros ob _. apply CD_ret; [lia| exact HW].
Qed.

Lemma cbound_le : forall n, 0 <= n -> rt_cbound n <= 4 * n + 13.
Proof.
  intros n Hn. unfold rt_cbound. rewrite ZRepro.zr_compress_bound_agrees.
  rewrite !Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_le_upper_bound n (2 ^ 12) n ltac:(lia) ltac:(nia)).
  pose proof (Z.div_le_upper_bound n (2 ^ 14) n ltac:(lia) ltac:(nia)).
  pose proof (Z.div_le_upper_bound n (2 ^ 25) n ltac:(lia) ltac:(nia)). lia.
Qed.

Definition ONESHOTB : Z := 2 ^ 31 + 6 * KG.

Lemma C_moneshot : forall pl data, C (moneshot ee zz pl data) ONESHOTB.
Proof.
  intros pl data. unfold moneshot. cbn [reff_g e_bind e_ret e_abort e_free]. cbv zeta. unfold ONESHOTB.
  destruct (RT_INPUT_CAP <? rlen data) eqn:EC; [eapply costs_mono; [| apply costs_ret]; lia|].
  apply Z.ltb_ge in EC. unfold RT_INPUT_CAP in EC.
  assert (Hn : 0 <= rlen data) by (unfold rlen; lia).
  change (zc_bound zz (rlen data)) with (rt_cbound (rlen data)).
  pose proof (cbound_le (rlen data) Hn) as HB.
  assert (HB0 : 0 <= rt_cbound (rlen data)).
  { unfold rt_cbound. rewrite ZRepro.zr_compress_bound_agrees. rewrite !Z.shiftr_div_pow2 by lia.
    pose proof (Z.div_pos (rlen data) (2 ^ 12)). pose proof (Z.div_pos (rlen data) (2 ^ 14)).
    pose proof (Z.div_pos (rlen data) (2 ^ 25)). lia. }
  apply (C_bindl _ _ (rt_cbound (rlen data) + (12401 + KG)) (COMP2B + rlen data + (12401 + KG)));
    [lia| unfold COMP2B; lia| unfold COMP2B; lia| apply C_xmalloc; lia|].
  intros comp.
  apply (C_bindl _ _ COMP2B (rlen data + (12401 + KG))); [unfold COMP2B; lia| lia| lia| apply C_compress2|].
  intros [cret cb]. apply (C_bindl _ _ 0 (rlen data + (12401 + KG))); [lia| lia| lia| apply C_mchk| intros _].
  apply (C_bindl _ _ (rlen data + (12401 + KG)) 0); [lia| lia| lia| apply C_xmalloc; lia|]. intros out.
  apply C_bind0; [apply C_uncompress2|]. intros [[uret outb] slen].
  apply C_bind0; [apply C_mchk| intros _]. cz.
Qed.

Lemma CW_mmem_loop : forall pl fuel r data off dk fin, WR r ->
  CW (mmem_loop ee zz pl fuel r data off dk fin) (fun p => WR (fst (fst p))).
Proof.
  intros pl fuel. induction fuel as [|fuel IH]; intros r data off dk fin HR;
    cbn [mmem_loop reff_g e_bind e_ret e_unr].
  - apply CW_unr.
  - dif_cw; [| apply CW_ret; exact HR]. cbv zeta.
    apply (CW_bind (fun q => WR (snd q))); [apply CW_mdeflate_step; exact HR|].
    intros [x r'] H'; cbn [snd] in H'. apply IH. exact H'.
Qed.

Lemma CD_mstream_mem : forall pl fuel data, PLB pl -> CD (mstream_mem ee zz pl fuel data) RINITB (fun _ => True).
Proof.
  intros pl fuel data HP. unfold mstream_mem. cbn [reff_g e_bind e_ret e_abort].
  apply (CD_bind WR _ _ _ RINITB 0); [unfold RINITB; lia| lia| lia| apply CD_mrun_init; exact HP|].
  intros r0 H0.
  apply (CD_bind (fun p => WR (fst (fst p))) _ _ _ 0 0); [lia| lia| lia| apply CD_of_CW; apply CW_mmem_loop; exact H0|].
  intros [[r1 dk] finished] H1. cbn [fst] in H1.
  apply (CD_bind WR _ _ _ 0 0); [lia| lia| lia| |].
  { apply CD_of_CW. destruct finished; [apply CW_ret; exact H1|].
    apply (CW_bind (fun q => WR (snd q))); [apply CW_mdeflate_step; exact H1|].
    intros [x r] H'. apply CW_ret. exact H'. }
  intros r2 _.
  apply CD_of_C. apply C_bind0; [apply C_mstream_done| intros _].
  apply C_bind0; [cz| intros _]. apply C_mrun_end.
Qed.

Lemma CW_mfile_loop : forall pl fuel r fd1 rbuf total dk, WR r ->
  CW (mfile_loop ee zz pl fuel r fd1 rbuf total dk) (fun p => WR (snd (fst p))).
Proof.
  intros pl fuel. induction fuel as [|fuel IH]; intros r fd1 rbuf total dk HR;
    cbn [mfile_loop reff_g e_bind e_ret e_abort e_unr]; [apply CW_unr|]. cbv zeta.
  apply (CW_bind (fun _ => True)); [apply CW_of_C; apply C_e_read|]. intros got _.
  destruct got as [bs|]; [| apply CW_ret; exact HR].
  dif_cw.
  - apply (CW_bind (fun q => WR (snd q))); [apply CW_mdeflate_step; exact HR|].
    intros [go r2] H2. apply CW_ret. exact H2.
  - dif_cw; [apply CW_unr|].
    apply (CW_bind (fun q => WR (snd q))); [apply CW_mdeflate_step; exact HR|].
    intros [go r2] H2; cbn [snd] in H2.
    destruct go; [apply IH; exact H2| apply CW_ret; exact H2].
Qed.

Lemma C_mfile_tail : forall r total, C (mfile_tail ee zz r total) 0.
Proof.
  intros r total. unfold mfile_tail. cbn [reff_g e_bind e_ret e_abort].
  apply C_bind0; [apply C_mstream_done| intros _].
  destruct (m_es zz r) as [exp off|fd eb buf]; [cz|].
  destruct (negb (is_nil buf)); [cz|]. apply C_bind0; [apply C_e_read| intros got; cz].
Qed.

Definition FILEB (n : Z) : Z := n + 2 ^ 21 + 9 * KG.

Lemma C_mstream_file : forall pl fuel name, PLB pl -> C (mstream_file ee zz pl fuel name) (FILEB (rlen name)).
Proof.
  intros pl fuel name HP. unfold mstream_file, FILEB. cbn [reff_g e_bind e_ret e_abort e_free e_open e_close].
  assert (Hn : 0 <= rlen name) by (unfold rlen; lia).
  destruct (_ || _ || _); [eapply costs_mono; [| apply costs_ret]; lia|].
  (*         (               (c)): the v6 getcwd test before the names "sys" and "proc" *)
  apply (C_bindl _ _ 0 (rlen name + 2 ^ 21 + 9 * KG)); [lia| lia| lia| destruct (rt_sysproc name); [apply C_e_getcwd| apply costs_ret]|].
  intros cw. destruct (negb cw); [eapply costs_mono; [| apply costs_ret]; lia|].
  apply (C_bindl _ _ (rlen name + 1 + (12401 + KG)) (RINITB + 2 * (65536 + (12401 + KG))));
    [lia| unfold RINITB; lia| unfold RINITB; lia| apply C_xmalloc; lia|].
  intros path.
  apply (C_bindl _ _ 0 (RINITB + 2 * (65536 + (12401 + KG)))); [lia| unfold RINITB; lia| lia| apply C_e_open|]. intros fd1.
  destruct (fd1 <? 0); [eapply costs_mono; [| apply C_gf]; unfold RINITB; lia|].
  (*          the v6 fstat of the first descriptor and its S_ISREG test *)
  apply (C_bindl _ _ 0 (RINITB + 2 * (65536 + (12401 + KG)))); [lia| unfold RINITB; lia| lia| apply C_e_fstat|]. intros st1.
  destruct (negb st1);
    [eapply costs_mono; [| apply C_bind0; [apply C_e_close| intros u; apply C_gf]]; unfold RINITB; lia|].
  apply (C_bindl _ _ 0 (RINITB + 2 * (65536 + (12401 + KG)))); [lia| unfold RINITB; lia| lia| apply C_e_open|]. intros fd2.
  apply (C_bindl _ _ 0 (RINITB + 2 * (65536 + (12401 + KG)))); [lia| unfold RINITB; lia| lia| apply C_gf|]. intros _.
  destruct (fd2 <? 0); [eapply costs_mono; [| apply C_e_close]; unfold RINITB; lia|].
  (*          the v6 fstat of the second descriptor and its S_ISREG test *)
  apply (C_bindl _ _ 0 (RINITB + 2 * (65536 + (12401 + KG)))); [lia| unfold RINITB; lia| lia| apply C_e_fstat|]. intros st2.
  destruct (negb st2);
    [eapply costs_mono; [| apply C_bind0; [apply C_e_close| intros u; apply C_e_close]]; unfold RINITB; lia|].
  destruct (CD_mrun_init pl HP) as [C0 M0].
  eapply (costs_mono _ _ (RINITB + 2 * (65536 + (12401 + KG)))); [lia|].
  apply (costs_bind_all gcost WR); [unfold RINITB; lia| lia| exact C0| exact M0|]. intros r0 H0.
  apply (C_bindl _ _ (65536 + (12401 + KG)) (65536 + (12401 + KG))); [lia| lia| lia| apply C_xmalloc; unfold RT_PIECE_MAX; lia|].
  intros rbuf.
  apply (C_bindl _ _ (65536 + (12401 + KG)) 0); [lia| lia| lia| apply C_xmalloc; unfold RT_PIECE_MAX; lia|]. intros eb.
  destruct (CW_mfile_loop pl fuel (mset_es zz r0 (MFile fd2 eb [])) fd1 rbuf 0 0 H0) as [C1 M1].
  eapply (costs_mono _ _ (0 + 0)); [lia|].
  apply (costs_bind_all gcost (fun p => WR (snd (fst p)))); [lia| lia| exact C1| exact M1|].
  intros [[go r1] total] H1.
  apply C_bind0; [destruct go; [apply C_mfile_tail| apply costs_ret]| intros [finished r2]].
  apply C_bind0; [apply C_mrun_end| intros _].
  apply C_bind0; [apply C_gf| intros _]. apply C_bind0; [apply C_gf| intros _].
  apply C_bind0; [apply C_e_close| intros _]. apply C_e_close.
Qed.

Definition HARNB (n : Z) : Z := n + 2 ^ 32 + 16 * KG.

Lemma C_rt_fuzz_one : forall fuel d, C (rt_fuzz_one ee zz fuel d) (HARNB (rlen d)).
Proof.
  intros fuel d. unfold rt_fuzz_one, HARNB. cbn [reff_g e_bind e_ret].
  pose proof (plan_b d) as HP. pose proof (RtPairADrv.plan_decode_len d) as HL.
  destruct (plan_decode d) as [pl rest]. cbn [fst snd] in HP, HL.
  assert (Hr : rlen rest <= rlen d) by (unfold rlen; lia).
  assert (Hr0 : 0 <= rlen rest) by (unfold rlen; lia).
  apply (C_bindl _ _ (rlen d + 2 ^ 32 + 16 * KG) 0); [lia| lia| lia| | intros _; apply costs_ret].
  destruct (p_file pl).
  - eapply costs_mono; [| apply C_mstream_file; exact HP]. unfold FILEB. lia.
  - apply (C_bindl _ _ ONESHOTB RINITB); [unfold ONESHOTB; lia| unfold RINITB; lia| unfold ONESHOTB, RINITB; lia|
      apply C_moneshot| intros _; exact (proj1 (CD_mstream_mem pl fuel rest HP))].
Qed.

(** ** 6. Spec/Stdio's output functions issue only write / ioctl nodes: they cost nothing *)
Section Io.
Variable get_so : St -> Stdio.stdout_st.
Variable set_so : Stdio.stdout_st -> St -> St.

Lemma C_upd_so : forall f, C (Stdio.upd_so get_so set_so f) 0.
Proof. intros f. unfold Stdio.upd_so. apply costs_upd. Qed.

Lemma C_rd_so : C (Stdio.rd_so get_so) 0.
Proof. unfold Stdio.rd_so. apply C_bind0; [apply costs_get| intros s; apply costs_ret]. Qed.

Lemma C_writev : forall fd buf s, C (Stdio.stdio_writev fd buf s) 0.
Proof.
  intros fd buf s. unfold Stdio.stdio_writev. apply costs_loop0. intros iovs. unfold Stdio.wv_body.
  apply C_bind0; [apply C_sys0; reflexivity| intros k; cz].
Qed.

Lemma C_stdio_write : forall s, C (Stdio.stdout_stdio_write get_so set_so s) 0.
Proof.
  intros s. unfold Stdio.stdout_stdio_write. apply C_bind0; [apply C_rd_so| intros so].
  apply C_bind0; [apply C_writev| intros _; apply C_upd_so].
Qed.

Lemma C_writefn : forall s, C (Stdio.stdout_writefn get_so set_so s) 0.
Proof.
  intros s. unfold Stdio.stdout_writefn. apply C_bind0; [apply C_rd_so| intros so].
  apply C_bind0; [| intros _; apply C_stdio_write].
  destruct (Stdio.so_first so); [| apply costs_ret].
  apply C_bind0; [apply C_upd_so| intros _]. apply C_bind0; [apply C_sys0; reflexivity| intros r].
  destruct r; [apply C_upd_so| apply costs_unr].
Qed.

Lemma C_fwritex : forall s, C (Stdio.stdout_fwritex get_so set_so s) 0.
Proof.
  intros s. unfold Stdio.stdout_fwritex, Stdio.stdout_towrite. apply C_bind0; [apply C_upd_so| intros _].
  apply C_bind0; [apply C_rd_so| intros so].
  destruct (_ <? _); [apply C_writefn|]. destruct (Stdio.so_lbf_nl so); [| apply C_upd_so]. cbv zeta.
  apply C_bind0; [| intros _; apply C_upd_so]. destruct (0 <? _); [apply C_writefn| apply costs_ret].
Qed.

Lemma C_vprintf : forall ps, C (Stdio.stdout_vprintf get_so set_so ps) 0.
Proof.
  intros ps. unfold Stdio.stdout_vprintf, Stdio.stdout_towrite. apply C_bind0; [apply C_upd_so| intros _].
  induction ps as [|p ps IH]; cbn [Stdio.out_pieces]; [apply costs_ret|].
  apply C_bind0; [apply C_fwritex| intros _; exact IH].
Qed.

Lemma C_exit_flush : C (Stdio.stdout_exit_flush get_so set_so) 0.
Proof.
  unfold Stdio.stdout_exit_flush. apply C_bind0; [apply C_rd_so| intros so].
  destruct (0 <? _); [apply C_writefn| apply costs_ret].
Qed.
End Io.

Lemma C_stderr_pieces : forall ps buf, C (Stdio.stderr_pieces (St := St) buf ps) 0.
Proof.
  induction ps as [|p ps IH]; intros buf; cbn [Stdio.stderr_pieces]; [apply costs_ret|].
  destruct (_ <? _); [apply C_bind0; [apply C_writev| intros _; apply IH]| apply IH].
Qed.

Lemma C_stderr_fprintf : forall ps, C (Stdio.stderr_fprintf (St := St) ps) 0.
Proof.
  intros ps. unfold Stdio.stderr_fprintf. apply C_bind0; [apply C_stderr_pieces| intros buf; apply C_writev].
Qed.

Lemma C_stderr_fwrite : forall s, C (Stdio.stderr_fwrite (St := St) s) 0.
Proof. intros s. unfold Stdio.stderr_fwrite. destruct (0 <? _); [apply C_writev| apply costs_ret]. Qed.

Lemma C_io_diag : forall d, C (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io d) 0.
Proof.
  intros d. change (Driver.io_diag OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io d) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.s_diag (St := St) d).
  destruct d; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.s_diag; first [apply C_stderr_fprintf| apply C_stderr_fwrite].
Qed.

Lemma C_io_exit : C (Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io) 0.
Proof. change (Driver.io_exit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io) with (Stdio.stdout_exit_flush Prog.ps_so Prog.set_so_ps). apply C_exit_flush. Qed.

(** ** 7. target_run: the payload copy, then up to four harness calls *)
Local Notation ops := (Target.ops (al_dm alA) (al_df alA) Prog.ps_so Prog.set_so_ps).
Local Notation fz := (rt_prog_g alA cu u2win).

Lemma HARNB_nn : forall n, 0 <= n -> 0 <= HARNB n.
Proof. intros n Hn. unfold HARNB. lia. Qed.

Lemma C_run_calls : forall fuel d k rc, C (TR.run_calls_g ops (fz fuel) d k rc) (Z.of_nat k * HARNB (rlen d)).
Proof.
  intros fuel d k. assert (Hd : 0 <= rlen d) by (unfold rlen; lia). pose proof (HARNB_nn _ Hd) as HN.
  induction k as [|k IH]; intros rc; cbn [TR.run_calls_g ZTarget.bind ZTarget.ret Target.ops].
  - eapply costs_mono; [| apply costs_ret]. lia.
  - apply (C_bindl _ _ (HARNB (rlen d)) (Z.of_nat k * HARNB (rlen d))); [lia| nia| lia| apply C_rt_fuzz_one|].
    intros rc'. eapply (costs_mono _ _ (0 + Z.of_nat k * HARNB (rlen d))); [lia|].
    apply costs_bind; [lia| nia| | intros _; apply IH].
    cbn [ZTarget.out_stdout Target.ops]. apply C_vprintf.
Qed.

Definition TRUNB (n : Z) : Z := n + (12400 + KG) + 4 * HARNB n.

Lemma C_target_run : forall fuel d cfg, C (TR.target_run_g ops (fz fuel) d [cfg]) (TRUNB (rlen d)).
Proof.
  intros fuel d cfg. unfold TR.target_run_g, TRUNB. cbn [ZTarget.bind ZTarget.ret ZTarget.lib_malloc ZTarget.lib_free
    Target.ops]. cbv zeta.
  assert (Hd : 0 <= rlen d) by (unfold rlen; lia). pose proof (HARNB_nn _ Hd) as HN.
  assert (HK : (Z.of_nat (Z.to_nat (Z.land cfg 3 + 1)) <= 4)%Z).
  { rewrite Z.land_ones with (n := 2) by lia. pose proof (Z.mod_pos_bound cfg (2 ^ 2) ltac:(lia)). lia. }
  apply (C_bindl _ _ (rlen d + (12400 + KG)) (4 * HARNB (rlen d))); [lia| lia| lia| |].
  - change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Prelim.zlength d) with (rlen d).
    destruct (rlen d =? 0); [eapply costs_mono; [| apply costs_ret]; lia|].
    apply (C_bindl _ _ (a_dcost (rlen d)) 0); [apply a_dcost_nn| lia| | apply C_dm| intros r; apply costs_ret].
    pose proof (a_dcost_le (rlen d) Hd). lia.
  - intros a. destruct a as [owned|]; [| eapply costs_mono; [| apply costs_ret]; lia].
    apply (C_bindl _ _ (Z.of_nat (Z.to_nat (Z.land cfg 3 + 1)) * HARNB (rlen d)) 0); [nia| lia| nia|
      apply C_run_calls|].
    intros rc. apply C_bind0; [| intros _; apply costs_ret].
    destruct owned; [apply C_df| apply costs_ret].
Qed.

(** ** 8. The driver (Driver_rt at the round trip's cap 2^29): the read loop doubles its buffer *)
Definition GRD (st : @Driver.rd_st Prog.bptr) : Z :=
  Z.max 0 (4 * (2 ^ 30 - 2 * Driver.rd_cap st)) + KG * Z.max 0 (29 - Z.log2 (Driver.rd_cap st)).

Lemma GRD_nn : forall st, 0 <= GRD st.
Proof. intros st. unfold GRD. nia. Qed.

Local Notation body := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA)).

Lemma HMAX_rt : exists k, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT = 2 ^ k /\ 16 <= k.
Proof. exists 26. split; [reflexivity| lia]. Qed.  (*          the v6 driver's cap is 2^26 (Driver_rt MAX_INPUT_RT) *)

Lemma msp_read_body : forall stage fd path st s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_inv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT st ->
  msp gcost (body stage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT fd path st) s (GRD st)
    (fun r _ => match r with inl st' => GRD st' | inr _ => 0 end).
Proof.
  intros stage fd path st s (L & Hc & j & Ej & Hj). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body_rt. cbv zeta.
  assert (G0 : 0 <= GRD st) by apply GRD_nn.
  apply (msp_bind gcost _ _ s (GRD st) (fun g _ => match g with None => 0 | Some st1 => GRD st1 end)).
  - destruct (_ =? Driver.rd_cap st).
    + destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT <=? Driver.rd_cap st) eqn:EM.
      * apply (msp_bind gcost _ _ s (GRD st) (fun _ _ => GRD st)); [apply C_io_diag; lia|].
        intros _ s'. apply msp_ret. exact G0.
      * apply Z.leb_gt in EM. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT in EM, Hc.
        assert (Hj2 : j <= 28).
        { destruct (Z.le_gt_cases j 28) as [|J]; [lia|]. exfalso.
          assert (2 ^ 29 <= 2 ^ j) by (apply Z.pow_le_mono_r; lia). lia. }
        assert (H16 : 2 ^ 16 <= Driver.rd_cap st) by (rewrite Ej; apply Z.pow_le_mono_r; lia).
        assert (H28 : Driver.rd_cap st <= 2 ^ 28) by (rewrite Ej; apply Z.pow_le_mono_r; lia).
        pose proof (a_dcost_le (Driver.rd_cap st * 2) ltac:(lia)) as HA.
        pose proof (a_dcost_nn (Driver.rd_cap st * 2)) as HA0.
        set (D := a_dcost (Driver.rd_cap st * 2)) in *.
        assert (LG : Z.log2 (Driver.rd_cap st) = j) by (rewrite Ej; apply Z.log2_pow2; lia).
        assert (LG2 : Z.log2 (Driver.rd_cap st * 2) = j + 1).
        { rewrite Ej. replace (2 ^ j * 2) with (2 ^ (j + 1)) by (rewrite Z.pow_add_r by lia; lia).
          apply Z.log2_pow2. lia. }
        assert (GE : GRD st = 4 * (2 ^ 30 - 2 * Driver.rd_cap st) + KG * (29 - j)) by (unfold GRD; rewrite LG; lia).
        assert (G0' : 0 <= GRD st - D) by lia.
        apply (msp_bind gcost _ _ s (GRD st) (fun _ _ => GRD st - D)); [apply C_dm; lia|].
        intros nb s'. destruct nb as [nb'|].
        -- apply (msp_bind gcost _ _ s' (GRD st - D) (fun _ _ => GRD st - D)); [apply C_df; lia|].
           intros _ s''. apply msp_ret. unfold GRD at 1. cbn [Driver.rd_cap]. rewrite LG2. lia.
        -- apply (msp_bind gcost _ _ s' (GRD st - D) (fun _ _ => GRD st - D)); [apply C_io_diag; lia|].
           intros _ s''. apply msp_ret. lia.
    + apply msp_ret. lia.
  - intros [st1|] s'.
    + assert (G1 : 0 <= GRD st1) by apply GRD_nn.
      apply (msp_bind gcost _ _ s' (GRD st1) (fun _ _ => GRD st1)); [apply msp_get; lia|].
      intros sx sx'. cbv zeta.
      apply (msp_bind gcost _ _ sx' (GRD st1) (fun _ _ => GRD st1)); [apply msp_sys; cbn; lia|].
      intros a s''. destruct a as [e|bs].
      * apply (msp_bind gcost _ _ s'' (GRD st1) (fun _ _ => GRD st1)); [apply C_io_diag; lia|].
        intros _ s3. apply msp_ret. lia.
      * match goal with |- context [if ?b then _ else _] => destruct b end;
          apply msp_ret; [lia| unfold GRD; cbn [Driver.rd_cap]; lia].
    + apply msp_ret. lia.
Qed.

Lemma C_read_loop : forall stage fd path fuel buf,
  C (Monad.mloop fuel (body stage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT fd path) (Driver.mkRd buf 65536 []))
    (4 * (2 ^ 30 - 2 ^ 17) + 13 * KG).
Proof.
  intros stage fd path fuel buf. apply costs_of_msp. intros s.
  replace (4 * (2 ^ 30 - 2 ^ 17) + 13 * KG) with (GRD (Driver.mkRd buf 65536 []))
    by (unfold GRD; cbn [Driver.rd_cap]; change (Z.log2 65536) with 16; lia).
  apply (msp_loop gcost (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_inv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT) GRD); [intros x _; apply GRD_nn| intros; lia| |].
  - intros x s0 Hx. split; [apply msp_read_body; exact Hx|].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_loop_body_rt_cap OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA) stage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT HMAX_rt fd path x Hx)
      as HM.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.Mall_mono _ (fun r => match r with inl x' => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_inv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT x' | inr _ => True end)) in HM;
      [exact (HM s0)|]. intros [x'|v]; auto.
  - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_inv. cbn [Driver.rd_content Driver.rd_cap]. split; [unfold Prelim.zlength; cbn; lia|]. split.
    + unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT. lia.
    + exists 16. split; [reflexivity| lia].
Qed.

Definition READB : Z := 2 ^ 33 + 14 * KG.

Lemma C_read_all : forall stage path, C (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA) stage OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT path) READB.
Proof.
  intros stage path. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all_rt, READB.
  assert (KG0 : 0 < KG) by lia.
  apply (C_bindl _ _ 0 (2 ^ 33 + 14 * KG)); [lia| lia| lia| apply C_sys0; reflexivity|]. intros r.
  destruct r as [e|fd]; [eapply costs_mono; [| apply C_bind0; [apply C_io_diag| intros _; apply costs_ret]]; lia|].
  pose proof (a_dcost_le 65536 ltac:(lia)) as HA. pose proof (a_dcost_nn 65536) as HA0.
  apply (C_bindl _ _ (a_dcost 65536) (4 * (2 ^ 30 - 2 ^ 17) + 13 * KG)); [lia| lia| lia| apply C_dm|]. intros b.
  destruct b as [buf|]; [| eapply costs_mono; [| apply C_bind0; [apply C_io_diag| intros _; apply costs_ret]]; lia].
  apply (C_bindl _ _ (4 * (2 ^ 30 - 2 ^ 17) + 13 * KG) 0); [lia| lia| lia| apply C_read_loop|].
  intros res. destruct res as [|buf' content]; [apply costs_ret|].
  apply C_bind0; [apply C_sys0; reflexivity| intros _; apply costs_ret].
Qed.

Definition MAINB : Z := READB + TRUNB (2 ^ 29).

Lemma C_main_rt : forall stage fuel argv,
  C (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model_rt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.io (al_dm alA) (al_df alA) stage Prog.alloc_init
       (fun cfg payload => TR.target_run_g ops (fz fuel) payload [cfg]) Prog.alloc_count OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT argv) MAINB.
Proof.
  intros stage fuel argv. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model_rt, MAINB, TRUNB, HARNB.
  destruct (negb _); [eapply costs_mono; [| apply C_bind0; [apply C_io_diag| intros _; apply costs_ret]];
    unfold READB; lia|].
  apply (costs_bind_all gcost (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_capQ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT) _ _ READB (2 ^ 29 + (12400 + KG) + 4 * (2 ^ 29 + 2 ^ 32 + 16 * KG)));
    [unfold READB; lia| lia| apply C_read_all| apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.read_all_rt_cap _ _ _ _ _ HMAX_rt)|].
  intros ra Hra. destruct ra as [|buf content]; [eapply costs_mono; [| apply costs_ret]; lia|].
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.rd_capQ] in Hra. cbv zeta.
  destruct (_ <? _); [eapply costs_mono; [| apply C_bind0; [apply C_io_diag| intros _;
    apply C_bind0; [apply C_df| intros _; apply costs_ret]]]; lia|].
  destruct (_ <? _); [eapply costs_mono; [| apply C_bind0; [apply C_io_diag| intros _;
    apply C_bind0; [apply C_df| intros _; apply costs_ret]]]; lia|].
  match goal with |- context [skipn (Z.to_nat (6 + ?k)) content] => set (payload := skipn (Z.to_nat (6 + k)) content) end.
  assert (HP : rlen payload <= rlen content) by (unfold payload, rlen; rewrite length_skipn; lia).
  (*          the v6 driver's cap 2^26 is below the bound 2^29 kept here *)
  assert (HC : rlen content < 2 ^ 29)
    by (change (rlen content < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT) in Hra;
        rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.MAX_INPUT_RT_pow in Hra; lia).
  assert (HP0 : 0 <= rlen payload) by (unfold rlen; lia).
  apply (C_bindl _ _ 0 (2 ^ 29 + (12400 + KG) + 4 * (2 ^ 29 + 2 ^ 32 + 16 * KG))); [lia| lia| lia| unfold Prog.alloc_init;
    apply costs_ret|]. intros _.
  apply (C_bindl _ _ (TRUNB (rlen payload)) 0); [unfold TRUNB, HARNB; lia| lia| unfold TRUNB, HARNB; lia|
    apply C_target_run|].
  intros status. apply C_bind0.
  - destruct (Z.testbit _ 15); [| apply costs_ret].
    apply C_bind0; [unfold Prog.alloc_count; apply costs_ret| intros n; apply costs_ret].
  - intros status'. apply C_bind0; [apply C_df| intros _; apply costs_ret].
Qed.

(** ** 9. THE WHOLE PROGRAM: the ASan whole program's grants sum to at most WHOLEB on every path *)
Definition WHOLEB : Z := MAINB.

Theorem whole_grant_spend : forall stage fuel argv,
  C (rt_whole_g alA cu u2win stage fuel argv) WHOLEB.
Proof.
  intros stage fuel argv. unfold rt_whole_g, rt_main_g, WHOLEB.
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Driver_rt.main_model_pin.
  apply (C_bindl _ _ MAINB 0); [unfold MAINB, READB, TRUNB, HARNB; lia| lia| lia| apply C_main_rt|].
  intros code. unfold Driver.exit_model. apply C_bind0; [apply C_io_exit| intros _; apply C_sys0; reflexivity].
Qed.

Lemma WHOLEB_val : WHOLEB = 2 ^ 33 + 14 * KG + (2 ^ 29 + (12400 + KG) + 4 * (2 ^ 29 + 2 ^ 32 + 16 * KG)).
Proof. reflexivity. Qed.

(** the bound is below the shape penalty, so every memory node on every path is a good one *)
Lemma WHOLEB_lt_PEN : WHOLEB < PEN.
Proof. rewrite WHOLEB_val. unfold PEN. lia. Qed.
End H.
