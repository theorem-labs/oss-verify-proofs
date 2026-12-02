(* W5BD clone (                  ,                     , the W5BR -> W5BD rule of b7's pairs): W5BR/G/Z_trbtA12.v md5                                 , its W5BR.G Requires to W5BD.G and haR to haI *)
(*                   , combined (B) 1.4 DEV prep (                         +                        ) of        's
   d5 stage copy: the build_tree bD_cells family's 1.4 model edits, as my ASan        twin: deflate_state 5968,
   dsD tail with bi_used h3 + pad and slid h4 + pad, five junk lists h0 .. h4. Hand items follow the build. *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA12.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA12.v from live:BOBb/Z_trbtA12.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 1570ff37407ef7b7ab76da0bb007005d *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt19p.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA13.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA8.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA10.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)















































(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Ltac plia0 := sf_clear_big; zify_prune_plain; Zify.zify; xlia zchecker.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | plia0 | tlia].

Definition hideP (P : Prop) : Prop := P.
Ltac hide H := lazymatch type of H with ?T => change T with (hideP T) in H end.
Ltac qlia := sf_clear_big; lia3.
Ltac plia := sf_clear_big; zify_prune_plain; Zify.zify; xlia zchecker.
Local Ltac reg_as e e' := replace (Z_to_bv 64 e) with (Z_to_bv 64 e') in * by (f_equal; qlia).

Fixpoint bt_cov (lo hi : Z) (W : list (Z * Z)) : Prop :=
  match W with [] => False | (a, b) :: W' => (a <= lo /\ hi <= b) \/ bt_cov lo hi W' end.
Fixpoint bt_allcov (W W' : list (Z * Z)) : Prop :=
  match W with [] => True | (lo, hi) :: W'' => bt_cov lo hi W' /\ bt_allcov W'' W' end.
Lemma bt_cov_outside : forall W lo hi x, bt_cov lo hi W -> outside W x -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros lo hi x Hc Ho; cbn in *; [contradiction|].
  destruct Ho as [Ho1 Ho2]. destruct Hc as [Hc|Hc]; [lia| eapply IH; eauto].
Qed.
Lemma bt_sub_fp_cov : forall W W', bt_allcov W W' -> sub_fp W W'.
Proof.
  induction W as [|[lo hi] W IH]; intros W' H x Hx; cbn in *; [exact I|].
  destruct H as [H1 H2]. split; [eapply bt_cov_outside; eauto| apply (IH W' H2 x Hx)].
Qed.
Ltac bt_cov_solve := first [ left; split; plia | right; bt_cov_solve ].
Ltac sub_fp_tac := apply bt_sub_fp_cov; cbn [bt_allcov bt_cov]; repeat (split; [bt_cov_solve|]); exact I.

Ltac transport_after_call_bt segs m m' MU WM :=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  sf_hide_poison;
  (repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | disjoint_goal ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | disjoint_goal ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ assumption | sf_unhide; sub_fp_tac ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end);
  transport_call_extra segs W m m' MU WM;
  sf_unhide.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.

Lemma toff_mod4 : forall t, toff t mod 4 = 0. Proof. destruct t; reflexivity. Qed.

Lemma cb_take : forall (m : mem) (A B : Z) (n k r : nat) (j : list byte),
  rw_cells bosegs m A [CB n j] -> (k + r)%nat = n -> B = A + Z.of_nat k ->
  exists j1 j2 : list byte, rw_cells bosegs m A [CB k j1] /\ rw_cells bosegs m B [CB r j2].
Proof.
  intros m A B n k r j FR Hn ->.
  apply (rw_cells_split_CB bosegs _ _ [] n _ [] [k; r]%nat) in FR; [| cbn; lia]. cbn [mk_CB_cells app] in FR.
  apply (proj1 (rw_cells_app _ _ [_] [_])) in FR as [P1 P2]. cbn [cells_size csize] in P2. rewrite Nat.add_0_r in P2.
  exn_2. split; [exact P1| exact P2].
Qed.

Lemma slots_split : forall (m : mem) A jj, rw_cells bosegs m A [CB 280 jj] ->
  exists j0 j8 j144 j152 j160 j168 j176 j184 j192 j200 j208 j216 : list byte,
    rw_cells bosegs m A [CB 8 j0] /\ rw_cells bosegs m (A + 8) [CB 136 j8] /\ rw_cells bosegs m (A + 144) [CB 8 j144; CB 8 j152]
    /\ rw_cells bosegs m (A + 160) [CB 8 j160] /\ rw_cells bosegs m (A + 168) [CB 8 j168] /\ rw_cells bosegs m (A + 176) [CB 8 j176; CB 8 j184]
    /\ rw_cells bosegs m (A + 192) [CB 8 j192; CB 8 j200] /\ rw_cells bosegs m (A + 208) [CB 8 j208] /\ rw_cells bosegs m (A + 216) [CB 64 j216].
Proof.
  intros m A jj FR.
  destruct (cb_take m A (A + 8) 280 8 272 _ FR eq_refl ltac:(lia)) as (j0 & r1 & P0 & R1). clear FR.
  destruct (cb_take m _ (A + 144) 272 136 136 _ R1 eq_refl ltac:(lia)) as (j8 & r2 & P8 & R2). clear R1.
  destruct (cb_take m _ (A + 160) 136 16 120 _ R2 eq_refl ltac:(lia)) as (j144 & r3 & P144 & R3). clear R2.
  destruct (cb_take m _ (A + 168) 120 8 112 _ R3 eq_refl ltac:(lia)) as (j160 & r4 & P160 & R4). clear R3.
  destruct (cb_take m _ (A + 176) 112 8 104 _ R4 eq_refl ltac:(lia)) as (j168 & r5 & P168 & R5). clear R4.
  destruct (cb_take m _ (A + 192) 104 16 88 _ R5 eq_refl ltac:(lia)) as (j176 & r6 & P176 & R6). clear R5.
  destruct (cb_take m _ (A + 208) 88 16 72 _ R6 eq_refl ltac:(lia)) as (j192 & r7 & P192 & R7). clear R6.
  destruct (cb_take m _ (A + 216) 72 8 64 _ R7 eq_refl ltac:(lia)) as (j208 & j216 & P208 & P216). clear R7.
  apply (rw_cells_split_CB bosegs _ _ [] 16 _ [] [8; 8]%nat) in P144; [| reflexivity]. cbn [mk_CB_cells app] in P144.
  apply (rw_cells_split_CB bosegs _ _ [] 16 _ [] [8; 8]%nat) in P176; [| reflexivity]. cbn [mk_CB_cells app] in P176.
  apply (rw_cells_split_CB bosegs _ _ [] 16 _ [] [8; 8]%nat) in P192; [| reflexivity]. cbn [mk_CB_cells app] in P192.
  lazymatch type of P144 with rw_cells _ _ _ [CB _ ?a; CB _ ?b] => lazymatch type of P176 with rw_cells _ _ _ [CB _ ?c; CB _ ?d] => lazymatch type of P192 with rw_cells _ _ _ [CB _ ?e; CB _ ?f] =>
    exists j0, j8, a, b, j160, j168, c, d, e, f; exists j208, j216 end end end.
  repeat (lazymatch goal with |- _ /\ _ => split end); assumption.
Qed.

Lemma slotsK_split : forall (m : mem) A (w : word) jk, rw_cells bosegs m A [C8 w; CB 88 jk] ->
  exists j288 j296 j304 j312 j352 j368 : list byte,
    rw_cells bosegs m A [C8 w; CB 8 j288; CB 8 j296; CB 8 j304] /\ rw_cells bosegs m (A + 32) [CB 40 j312] /\ rw_cells bosegs m (A + 72) [CB 16 j352] /\ rw_cells bosegs m (A + 88) [CB 8 j368].
Proof.
  intros m A w jk FR.
  apply (rw_cells_split_CB bosegs _ _ [C8 w] 88 _ [] [8; 8; 8; 40; 16; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: nil) =>
    pose proof (proj1 (rw_cells_app m A [c0; c1; c2; c3] [c4; c5; c6]) FR) as [P280 R1]; clear FR;
    pose proof (proj1 (rw_cells_app m _ [c4] [c5; c6]) R1) as [P312 R2]; clear R1;
    pose proof (proj1 (rw_cells_app m _ [c5] [c6]) R2) as [P352 P368]; clear R2;
    cbn [app cells_size csize Nat.add length le8 word_to_le_bytes Z_to_le_bytes] in P312, P352, P368 end.
  rewrite ?length_le8 in *.
  lazymatch type of P280 with rw_cells _ _ _ [_; CB _ ?a; CB _ ?b; CB _ ?c] => lazymatch type of P312 with rw_cells _ _ _ [CB _ ?d] =>
  lazymatch type of P352 with rw_cells _ _ _ [CB _ ?e] => lazymatch type of P368 with rw_cells _ _ _ [CB _ ?f] => exists a, b, c, d, e, f end end end end.
  split; [exact P280|]. split; [eapply rw_cells_sim; [exact P312| cbn; auto]|].
  split; [match goal with H : rw_cells bosegs m ?B _ |- rw_cells bosegs m ?B' _ => replace B' with B by lia; exact H end|].
  match goal with H : rw_cells bosegs m ?B [CB 8 _] |- rw_cells bosegs m ?B' _ => replace B' with B by lia; exact H end.
Qed.

Ltac join2 H1 H2 :=
  let J := fresh "J" in
  lazymatch type of H1 with rw_cells _ ?m ?A ?l1 => lazymatch type of H2 with rw_cells _ _ ?B ?l2 =>
    assert (J : rw_cells bosegs m A (l1 ++ l2))
      by (apply (proj2 (rw_cells_app m A l1 l2)); split; [exact H1| replace (A + Z.of_nat (cells_size l1)) with B by (cbn [cells_size csize Nat.add]; qlia); exact H2]);
    clear H1 H2; cbn [app] in J; rename J into H1 end end.

Ltac split_at H k H2 :=
  lazymatch type of H with rw_cells _ ?m ?A ?l =>
    let l1 := eval cbn [firstn skipn] in (firstn k l) in let l2 := eval cbn [firstn skipn] in (skipn k l) in
    let J := fresh "J" in
    pose proof (proj1 (rw_cells_app m A l1 l2) H) as [J H2]; clear H; rename J into H; cbn [cells_size csize Nat.add] in H2 end.

Ltac name_groupsA A Hh D G :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    match goal with H : u8arr bosegs mm _ (u16s (avct _ _ _)) |- _ => rename H into A end;
    match goal with H : u32arr bosegs mm _ _ |- _ => rename H into Hh end;
    match goal with H : u8arr bosegs mm _ (av8 _ _) |- _ => rename H into D end;
    match goal with H : rw_cells bosegs mm (dl_As _ + 5300) _ |- _ => rename H into G end
  end.

Section REST.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Lemma bt_restA : forall (s : deflate_state) (t : tree_id) (T N dsc Fr lo : Z) (hh g0 g1 g2 g3 g4 jh js js4 jj jk : list byte)
    (x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct (tree_fc s t) (tree_dl s t) N)) -> u32arr bosegs m (dl_As L + 3008) (av32 (ds_heap s) 573) ->
  u8arr bosegs m (dl_As L + 5308) (av8 (ds_depth s) 573) ->
  rw_cells bosegs m (dl_As L + 5300) [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))] ->
  rw_cells bosegs m (dl_As L + 5881) (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) ->
  rw_cells bosegs m dsc [C8 (wz T); C4 (wz (max_code s t)); CB 4 hh; C8 (wz (SDA_A t))] ->
  ro_cells bosegs m (SDA_A t) (sdA_cells t) ->
  rw_cells bosegs m Fr [CB 24 jh] -> rw_cells bosegs m (Z.shiftr Fr 3 + SHB) [CB 12 js; CB 4 js4] ->
  rw_cells bosegs m (bv_unsigned x9) [CB 280 jj] -> rw_cells bosegs m (bv_unsigned x9 + 280) [C8 (wz (dl_As L)); CB 88 jk] ->
  stk bosegs m lo (bv_unsigned x9) ->
  mem_inv bosegs m ->
  (forall m', munch (WFA L T N dsc x9 Fr lo) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  bt_safe s t -> T = dl_As L + toff t -> N = tsize t -> dsc = dl_As L + bt_desc t ->
  arr_len (tree_fc s t) = N -> arr_len (tree_dl s t) = N -> arr_len (ds_heap s) = 573 -> arr_len (ds_depth s) = 573 ->
  (dl_As L + 5968 <= 0x10000 \/ SEGTOP_A <= dl_As L) ->
  SEGTOP_A <= Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) ->
  (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  0xc3928 <= Z.shiftr Fr 3 + SHB ->
  dl_As L + 5968 <= lo -> SEGTOP_A <= lo -> lo + Z_PQ_STACK <= bv_unsigned x9 -> Fr + 128 <= lo -> Z.shiftr Fr 3 + SHB + 16 <= lo ->
  bv_unsigned x9 + 480 <= 2^47 -> bv_unsigned x9 mod 8 = 0 ->
  evt bosegs (btA_mid_post L s t T N dsc Fr lo hh x8 x9 gp tp F fc m)
    (MS (mkR (wz BT_RETSM) x9 gp tp x5 x6 x7 x8 x9 (wz Fr) x11 x12 x13 x14 x15 x16 x17 (wz dsc) x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) x28 x29 x30 x31)
        F (wz BT_RETSM) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR HPA DPA GC GD Gdsc SD HDR SHF FRM FRK STK MI AM0 SAFE ET EN Edsc LFC LDL LHP LDP BsK F0 F64 FH SEPfs SEPsA SEPfA SH0 LOs LOt LO SEPf9 SEPs9 SPH SP8.
  pose proof (munch_refl (WFA L T N dsc x9 Fr lo) m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & _ & _ & _ & _ & _).
  unfold SEGTOP_A in BsK, F0, LOt. unfold Z_PQ_STACK in LO.
  pose proof (toff_tsize t) as Rtt. pose proof (toff_mod4 t) as Rt4. pose proof (bt_desc_facts t) as (Rdsc & Rd8).
  pose proof (RefBuildTree1.elems_range t) as RE. pose proof (RefBuildTree1.tsize_elems t) as EN2.
  pose proof (sd_ml_range t) as RML. pose proof (SDA_A_range t) as RSDA. pose proof (SDA_A_al32 t) as ASDA. pose proof (STP_A_range t) as RSTP. pose proof (XP_A_range t) as RXP.
  destruct (Z_tr_bt19p.safe_s0 s t SAFE) as (RFC0 & ROL0 & RSL0). rewrite <- EN in RFC0.
  pose proof (avct_zlength (tree_fc s t) (tree_dl s t) N ltac:(qlia)) as LCT. pose proof (av32_zlength (ds_heap s) 573 ltac:(qlia)) as L32.
  pose proof (av8_zlength (ds_depth s) 573 ltac:(qlia)) as L8.
  assert (ALT : T mod 4 = 0) by (rewrite ET; clear - Rs Rt4; Z.div_mod_to_equations; lia).
  assert (D8 : dsc mod 8 = 0) by (rewrite Edsc; clear - Rs Rd8; Z.div_mod_to_equations; lia).
  assert (SP9 : dl_As L + 5968 <= bv_unsigned x9) by (clear - LOs LO; lia).
  assert (F9 : Fr + 128 <= bv_unsigned x9) by (clear - SEPf9 LO; lia).
  assert (S9 : Z.shiftr Fr 3 + SHB + 16 <= bv_unsigned x9) by (clear - SEPs9 LO; lia).
  hide SEPfs. hide SEPsA. hide SEPfA. hide BsK.

  destruct Rs as (Rs0 & Rs16 & Rs47). hide Rs16.
  hide F64. hide SP8. hide ALT. hide D8. hide ASDA. hide Rd8. hide Rt4.

  assert (SUBB1 : sub_fp [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUBB2 : sub_fp [(dl_As L + 5300, dl_As L + 5308); (bv_unsigned x9 + 216, bv_unsigned x9 + 280); (bv_unsigned x9 + 312, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376)]
                          (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB1 : sub_fp [(T, T + 4 * N); (dl_As L + 3008, dl_As L + 5881)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB2 : sub_fp [(T, T + 4 * N); (dl_As L + 3008, dl_As L + 5968); (bv_unsigned x9 + 280, bv_unsigned x9 + 312)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB23 : sub_fp [(dsc + 8, dsc + 12); (bv_unsigned x9 + 160, bv_unsigned x9 + 168); (bv_unsigned x9 + 192, bv_unsigned x9 + 208)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB3 : sub_fp [(lo, bv_unsigned x9); (dl_As L + 3008, dl_As L + 5300)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB34 : sub_fp [(bv_unsigned x9, bv_unsigned x9 + 8); (bv_unsigned x9 + 144, bv_unsigned x9 + 160); (bv_unsigned x9 + 168, bv_unsigned x9 + 176); (bv_unsigned x9 + 208, bv_unsigned x9 + 216);
                          (bv_unsigned x9 + 256, bv_unsigned x9 + 352)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.
  assert (SUB4 : sub_fp [(lo, bv_unsigned x9); (T, T + 4 * N); (dl_As L + 3008, dl_As L + 5881)] (WFA L T N dsc x9 Fr lo)) by sub_fp_tac.

  unfold bD_cells in GD. unfold sdA_cells in SD.
  destruct (slots_split m (bv_unsigned x9) jj FRM) as (j0 & j8 & j144 & j152 & j160 & j168 & j176 & j184 & j192 & j200 & j208 & j216
                                                     & P0 & J8 & P144 & P160 & P168 & P176 & P192 & P208 & S216). clear FRM.
  destruct (slotsK_split m (bv_unsigned x9 + 280) (wz (dl_As L)) jk FRK) as (j288 & j296 & j304 & j312 & j352 & j368 & P280 & S312 & J352 & P368). clear FRK.
  replace (bv_unsigned x9 + 280 + 32) with (bv_unsigned x9 + 312) in S312 by qlia. replace (bv_unsigned x9 + 280 + 72) with (bv_unsigned x9 + 352) in J352 by qlia.
  replace (bv_unsigned x9 + 280 + 88) with (bv_unsigned x9 + 368) in P368 by qlia.

  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192); (dl_As L + 5300, dl_As L + 5308);
                          (bv_unsigned x9 + 216, bv_unsigned x9 + 280); (bv_unsigned x9 + 312, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376)] m) as MUp.
  pose proof (munch_refl [(Fr, Fr + 24); (Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (bv_unsigned x9 + 176, bv_unsigned x9 + 192)] m) as MUb1.
  pose proof MUp as MU12.
  pose proof (conj ARR (conj HPA (conj DPA GD))) as BIG. clear ARR HPA DPA GD.
  pose proof (conj Gdsc (conj GC (conj SD (conj S216 (conj P280 (conj S312 P368)))))) as BIG1. clear Gdsc GC SD S216 P280 S312 P368.
  pose proof (conj P0 (conj J8 (conj P144 (conj P160 (conj P168 (conj P192 (conj P208 (conj J352 STK)))))))) as BIG2. clear P0 J8 P144 P160 P168 P192 P208 J352 STK.

  callx (bt_proB1 RT AF Σ L LAY INs Fr dsc jh js js4 j176 j184) drop HDR SHF P176.
  1:{ exact HDR. } 1:{ exact SHF. } 1:{ exact P176. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBB1 MU WM AM0). }
  1:{ qlia. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ exact F9. } 1:{ exact S9. }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. }
  match goal with H1 : rw_cells bosegs ?mm Fr btF_hdr, H2 : rw_cells bosegs ?mm _ (btF_sh0 js4), H3 : rw_cells bosegs ?mm (bv_unsigned x9 + 176) _ |- _ =>
    rename H1 into HDR1; rename H2 into SHF1; rename H3 into P176a end.

  destruct BIG1 as (Gdsc & GC & SD & S216 & P280 & S312 & P368).
  lazymatch type of MUb1 with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in Gdsc; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA Edsc Rdsc Rs0 Rs16 Rs47 SP9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in GC; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA Rs0 Rs16 Rs47 SP9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (ro_cells_transport bosegs W ma mb) in SD; [| exact MUb1| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F0 SH0 S9 RSDA; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in S216; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P280; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add length le8 word_to_le_bytes Z_to_le_bytes]; first [clear - F9 S9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in S312; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P368; [| exact MUb1| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9; lia | unfold hideP in *; lia]] end.
  clear MUb1.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(lo, bv_unsigned x9 + 8); (bv_unsigned x9 + 144, bv_unsigned x9 + 176); (bv_unsigned x9 + 192, bv_unsigned x9 + 352); (bv_unsigned x9 + 368, bv_unsigned x9 + 376);
                            (dsc + 8, dsc + 12); (T, T + 4 * N); (dl_As L + 3008, dl_As L + 5968)] mm) as MUq;
    pose proof (wmono_refl bosegs mm) as WMq end.
  pose proof (conj HDR1 (conj SHF1 P176a)) as ENDP. clear HDR1 SHF1 P176a.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (bt_proB2 RT AF Σ L LAY INs Fr dsc (SDA_A t) T (max_code s t) (STP_A t) (XP_A t) (sd_extra_base t) (sd_elems t) (sd_max_length t) hh [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0]
             j216 j288 j296 j304 j312 j368 (wz (ds_heap_len s)) (wz (ds_heap_max s))) drop GC S216 S312 P368 SD end.
  1:{ exact Gdsc. } 1:{ exact SD. } 1:{ exact GC. } 1:{ exact S216. } 1:{ exact P280. } 1:{ exact S312. } 1:{ exact P368. } 1:{ eassumption. } 1:{ exact (shz_or_sdesc RT AF Σ t). }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUBB2 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. } 1:{ qlia. } 1:{ clear - F0 RSDA F9; lia. } 1:{ clear - BsK RSDA; unfold hideP in BsK; lia. } 1:{ clear - ASDA; unfold hideP in ASDA; Z.div_mod_to_equations; lia. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact ALT. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. } 1:{ exact FH. }
  match goal with H1 : rw_cells bosegs ?mm (dl_As L + 5300) _, H2 : rw_cells bosegs ?mm (bv_unsigned x9 + 216) _, H3 : rw_cells bosegs ?mm (bv_unsigned x9 + 312) _,
                   H4 : rw_cells bosegs ?mm (bv_unsigned x9 + 368) _, H5 : rw_cells bosegs ?mm (bv_unsigned x9 + 280) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename H1 into GC; rename H2 into S216a; rename H3 into S312a; rename H4 into P368a; rename H5 into P280a end.
  destruct BIG as (ARR & HPA & DPA & GD).
  lazymatch type of MUp with munch ?W ?ma ?mb =>
    apply (u8arr_transport bosegs W ma mb) in ARR; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - LCT SEPfA SEPsA SP9 ET EN Rtt Rs0 Rs16 Rs47; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (u32arr_transport bosegs W ma mb) in HPA; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - L32 SEPfA SEPsA SP9 Rs0 Rs16 Rs47; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (u8arr_transport bosegs W ma mb) in DPA; [| exact MUp| exact WM| cbn [disjoint_from]; first [clear - L8 SEPfA SEPsA SP9 Rs0 Rs16 Rs47; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in GD; [| exact MUp| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - SEPfA SEPsA SP9 Rs0 Rs16 Rs47; unfold hideP in *; lia | unfold hideP in *; lia]] end.
  clear MUp.
  destruct BIG2 as (P0 & J8 & P144 & P160 & P168 & P192 & P208 & J352 & STK).
  lazymatch type of MU12 with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in P0; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in J8; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P144; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P160; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P168; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P192; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P208; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in J352; [| exact MU12| exact WM| cbn [disjoint_from cells_size csize Nat.add]; first [clear - F9 S9 SP9; lia | unfold hideP in *; lia]];
    apply (stk_transport_disjoint bosegs W ma mb) in STK; [| exact MU12| exact WM| cbn [disjoint_from]; first [clear - SEPf9 SEPs9 LOs LO Rs0 Rs16 Rs47; unfold hideP in *; lia | unfold hideP in *; lia]] end.
  clear MU12.

  split_at S216a 5%nat FRA. replace (bv_unsigned x9 + 216 + 40) with (bv_unsigned x9 + 256) in FRA by qlia.
  split_at S312a 1%nat FRB. replace (bv_unsigned x9 + 312 + 8) with (bv_unsigned x9 + 320) in FRB by qlia.
  split_at FRB 3%nat P344. replace (bv_unsigned x9 + 320 + 24) with (bv_unsigned x9 + 344) in P344 by qlia.
  rename S216a into G216. rename S312a into P312.

  set (XT := wz T) at 2. replace XT with (wz (T + 4 * 0)) by (subst XT; f_equal; qlia). clear XT.
  reg_as (T + 2) (T + 4 * 0 + 2). replace (wz 2) with (wz (4 * 0 + 2)) by (f_equal; qlia).
  name_term R1 ER1 (L1 t (Z_tr_bt19p.btX0 s t) 0 (-1)).
  lazymatch type of FRB with rw_cells _ _ _ [_; CB 8 ?jb; _] =>
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (bt_loop1A RT AF Σ L LAY INs (Z.to_nat (sd_elems t) - 1) s t T N (tree_fc s t) (ds_bl_count s) 573 (ds_opt_len s) (ds_static_len s) (max_code s t) R1 mm
                    (tree_dl s t) (ds_heap s) 0 (ds_depth s) 0 (-1) (wz (sd_elems t)) jb) drop ARR HPA DPA GC LCT L32 L8 end end.
  1:{ exact ARR. } 1:{ exact HPA. } 1:{ exact DPA. } 1:{ exact GC. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB1 MU WM AM0). }
  1:{ unfold bt1_slotsA. exact FRA. } 1:{ unfold bt1_slotsB. exact FRB. } 1:{ exact SP9. } 1:{ exact SPH. }
  1:{ exact ALT. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LHP. } 1:{ exact LDP. } 1:{ exact RFC0. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ unfold Z_tr_bt19p.btX0 in ER1. exact ER1. }
  match goal with H : R1 = (bt_upd _ _ _ ?dl1 ?hp1 ?hl1 _ ?dp1 _ _ _ _, ?mc1) |- _ =>
    rename H into ER1';
    assert (E1 : build_tree_loop1 (Z.to_nat (sd_elems t)) (Z_tr_bt19p.btX0 s t) t (sd_elems t) 0 (-1) = (bt_upd s t (tree_fc s t) dl1 hp1 hl1 573 dp1 (ds_bl_count s) (ds_opt_len s) (ds_static_len s) (max_code s t), mc1))
      by (rewrite <- ER1', ER1; unfold L1; rewrite Z.sub_0_r; reflexivity);
    clear ER1 ER1';
    pose proof (avct_zlength (tree_fc s t) dl1 N ltac:(qlia)) as LCT1; pose proof (av32_zlength hp1 573 ltac:(qlia)) as L32_1; pose proof (av8_zlength dp1 573 ltac:(qlia)) as L8_1 end.

  name_groupsA ARR1 HPA1 DPA1 GC1.
  lazymatch type of E1 with _ = (?X1, ?mc1) => name_term R2 ER2 (build_tree_loop2 2 X1 t mc1) end.
  unfold abt1R.
  lazymatch type of FRB with rw_cells _ _ _ [_; CB 8 ?jb; _] =>
  lazymatch type of P280a with rw_cells _ _ _ [_; CB 8 ?ja; CB 8 ?jc; CB 8 ?jd] =>
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E1 with _ = (bt_upd _ _ _ ?dl1 ?hp1 ?hl1 _ ?dp1 _ _ _ _, ?mc1) =>
    callx (bt_loop2A RT AF Σ L LAY INs s t T N hl1 mc1 (STP_A t) 573 (ds_opt_len s) (ds_static_len s) (max_code s t) (tree_fc s t) dl1 hp1 dp1 (ds_bl_count s) g0 g1 g2 g3 g4 ja jc jd jb R2 mm)
      drop ARR1 HPA1 DPA1 GC1 GD P280a LCT1 L32_1 L8_1 end end end end.
  1:{ exact ARR1. } 1:{ exact HPA1. } 1:{ exact DPA1. } 1:{ exact GC1. } 1:{ unfold bD_cells. exact GD. } 1:{ exact P280a. } 1:{ unfold bt1_slotsB. exact FRB. } 1:{ exact SP9. } 1:{ exact SPH. }
  1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB2 MU WM AM0). }
  1:{ exact ALT. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact LFC. } 1:{ assumption. } 1:{ assumption. }
  1:{ apply (stree_viewA_of RT AF Σ t). } 1:{ apply STP_A_mod4. } 1:{ qlia. } 1:{ qlia. } 1:{ exact ROL0. } 1:{ exact RSL0. }
  1:{ exact ER2. }
  match goal with H : R2 = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) |- _ =>
    rename H into ER2'; pose proof ER2' as E2; rewrite ER2 in E2; clear ER2 ER2' R2;
    pose proof (avct_zlength fc2 dl1 N ltac:(qlia)) as LCT2; pose proof (av32_zlength hp2 573 ltac:(qlia)) as L32_2; pose proof (av8_zlength dp2 573 ltac:(qlia)) as L8_2 end.
  match goal with HG : rw_cells bosegs _ (dl_As L + 5881) (bD_cells _ _ _ _ _ _ _ _ _) |- _ => unfold bD_cells in HG; rename HG into GD2 end.
  match goal with HP : rw_cells bosegs _ (bv_unsigned x9 + 280) (bt2_slotsP _ _ _) |- _ => rename HP into P280b end.
  destruct (Z_tr_bt19p.safe_s3 s t SAFE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 E2) as (PQ2 & RDP2 & RFC2 & S7). rewrite <- EN in PQ2, RFC2.
  lazymatch type of E2 with _ = (bt_upd _ _ _ _ _ ?hl2 _ _ _ _ _ _, ?mc2) => assert (Rhl2 : 2 <= hl2 <= sd_elems t) by qlia; assert (Rmc2 : -1 <= mc2 <= sd_elems t) by qlia end.

  name_groupsA ARR2 HPA2 DPA2 GC2.
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
  lazymatch type of P280b with rw_cells _ _ _ (bt2_slotsP _ _ ?jc) =>
    callx (bt_glue23 RT AF Σ L LAY INs T hl2 (STP_A t) mc2 dsc (max_code s t) (SDA_A t) Fr hh j160 j192 j200 jc) drop P160 P192 Gdsc end end.
  1:{ exact P160. } 1:{ exact P192. } 1:{ unfold g216_slots. exact G216. } 1:{ exact P280b. } 1:{ exact Gdsc. } 1:{ eassumption. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB23 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ exact D8. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. }
  match goal with H1 : rw_cells bosegs ?mm (bv_unsigned x9 + 160) _, H2 : rw_cells bosegs ?mm (bv_unsigned x9 + 192) _, H3 : rw_cells bosegs ?mm dsc _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename H1 into P160a; rename H2 into P192a; rename H3 into Gdsc3 end.
  lazymatch type of E2 with _ = (bt_upd _ _ _ _ _ ?hl2 _ _ _ _ _ _, _) => rewrite (Z.shiftr_div_pow2 hl2 1) by qlia; change (2 ^ 1) with 2 end.

  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
    name_term R3 ER3 (build_tree_loop3 (Z.to_nat (hl2 / 2)) (bt_upd s t fc2 dl1 hp2 hl2 573 dp2 (ds_bl_count s) ol2 sl2 mc2) t (hl2 / 2));
    pose proof ER3 as ER3S; replace (Z.to_nat (hl2 / 2)) with (S (Z.to_nat (hl2 / 2) - 1)) in ER3S by (clear - Rhl2; Z.div_mod_to_equations; lia) end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
  lazymatch type of P280b with rw_cells _ _ _ (bt2_slotsP _ _ ?jc) =>
    callx (bt_loop3A RT AF Σ L LAY INs (Z.to_nat (hl2 / 2) - 1) s t T N hl2 573 (hl2 / 2) lo fc2 dl1 hp2 dp2 (ds_bl_count s) ol2 sl2 mc2 R3 jc mm) drop HPA2 DPA2 GC2 STK L32_2 end end end.
  1:{ exact HPA2. } 1:{ exact DPA2. } 1:{ exact GC2. }
  1:{ eapply ct_readable_rw; [exact ARR2| qlia| qlia| cbn [disjoint_from]; qlia]. }
  1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB3 MU WM AM0). }
  1:{ exact STK. } 1:{ exact P280b. } 1:{ unfold Z_PQ_STACK; exact LO. } 1:{ exact LOs. } 1:{ unfold SEGTOP_A; exact LOt. } 1:{ exact SPH. }
  1:{ exact ALT. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ assumption. }
  1:{ exact PQ2. } 1:{ exact RFC2. } 1:{ exact RDP2. } 1:{ qlia. } 1:{ clear - Rhl2; Z.div_mod_to_equations; lia. } 1:{ qlia. } 1:{ exact ER3S. }
  match goal with H : R3 = bt_upd _ _ _ _ ?hp3 _ _ _ _ _ _ _ |- _ =>
    rename H into E3; clear ER3S; pose proof (av32_zlength hp3 573 ltac:(qlia)) as L32_3 end.

  name_groupsA ARR3 HPA3 DPA3 GC3.
  match goal with HS : stk bosegs ?mm lo _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename HS into STK3 end.
  unfold bt2_slotsP in P280b. join2 FRA P280b. join2 FRA P312. join2 FRA FRB. join2 FRA P344. rename FRA into S256.
  lazymatch type of E2 with _ = (bt_upd _ _ ?fc2 ?dl1 ?hp2 ?hl2 _ ?dp2 _ ?ol2 ?sl2 _, ?mc2) =>
  lazymatch type of S256 with rw_cells _ _ _ [_; _; _; _; _; CB 8 ?jc; _; _; _; CB 8 ?jb; _; _] =>
    callx (bt_glue34 RT AF Σ L LAY INs T hl2 573 (sd_elems t) mc2 j0 j144 j152 j168 j208 jc jb) drop P0 P144 P168 P208 S256 end end.
  1:{ exact P0. } 1:{ exact P144. } 1:{ exact P168. } 1:{ exact P208. } 1:{ unfold g34_slots_in, bt2_slotsP. exact S256. } 1:{ exact GC3. } 1:{ eassumption. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB34 MU WM AM0). }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SP8. } 1:{ qlia. }
  match goal with H1 : rw_cells bosegs ?mm (bv_unsigned x9) _, H2 : rw_cells bosegs ?mm (bv_unsigned x9 + 144) _, H3 : rw_cells bosegs ?mm (bv_unsigned x9 + 168) _,
                   H4 : rw_cells bosegs ?mm (bv_unsigned x9 + 208) _, H5 : rw_cells bosegs ?mm (bv_unsigned x9 + 256) _, H6 : rw_cells bosegs ?mm (dl_As L + 5300) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    rename H1 into P0a; rename H2 into P144a; rename H3 into P168a; rename H4 into P208a; rename H5 into S256a; rename H6 into GC4 end.

  lazymatch type of E3 with R3 = ?X3 => name_term R4 ER4 (build_tree_loop4 573 X3 t (sd_elems t)) end.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
  lazymatch type of E3 with R3 = bt_upd _ _ ?fc2 ?dl1 ?hp3 ?hl2 _ ?dp2 _ ?ol2 ?sl2 ?mc2 =>
    callx (bt_loop4A RT AF Σ L LAY INs 573 s t T N hl2 573 (sd_elems t) lo (sd_elems t) fc2 dl1 hp3 dp2 (ds_bl_count s) ol2 sl2 mc2 R4 mm) drop ARR3 HPA3 DPA3 GC4 S256a STK3 LCT2 L8_2 L32_3 end end.
  1:{ exact ARR3. } 1:{ exact HPA3. } 1:{ exact DPA3. } 1:{ exact GC4. } 1:{ exact S256a. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. }
  1:{ exact (AM_shift RT Σ _ _ _ _ SUB4 MU WM AM0). }
  1:{ exact STK3. } 1:{ unfold Z_PQ_STACK; exact LO. } 1:{ exact LOs. } 1:{ unfold SEGTOP_A; exact LOt. } 1:{ exact SPH. }
  1:{ exact ALT. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. } 1:{ assumption. }
  1:{ assumption. } 1:{ exact RFC2. } 1:{ exact RDP2. }
  1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ qlia. } 1:{ exact ER4. }
  match goal with H : R4 = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ _ _ _ |- _ =>
    rename H into ER4'; pose proof ER4' as E4; rewrite ER4 in E4; clear ER4 ER4';
    pose proof (avct_zlength fc4 dl4 N ltac:(qlia)) as LCT4; pose proof (av32_zlength hp4 573 ltac:(qlia)) as L32_4; pose proof (av8_zlength dp4 573 ltac:(qlia)) as L8_4 end.

  lazymatch type of E4 with _ = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ ?ol2 ?sl2 ?mc2 =>
    destruct (S7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3 E4 ltac:(assumption) ltac:(qlia)) as (RHP7 & RDL7 & OK1 & OK23 & LEN15) end.
  rewrite <- EN in RHP7, RDL7. clear S7.
  pose proof E3 as E3x. rewrite ER3 in E3x.
  pose proof (Z_tr_bt19p.build_tree_flat s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E1 E2 E3x E4) as EBT.

  name_groupsA ARR4 HPA4 DPA4 GC5.
  match goal with H1 : rw_cells bosegs ?mm (bv_unsigned x9 + 256) _, HS : stk bosegs ?mm lo _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H1 into S256b; rename HS into STK4 end.
  destruct ENDP as (HDR1 & SHF1 & P176a). unfold btF_hdr in HDR1. unfold btF_sh0 in SHF1.
  lazymatch type of MUq with munch ?W ?ma ?mb =>
    apply (rw_cells_transport bosegs W ma mb) in HDR1; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SEPf9 SEPfA Edsc Rdsc ET EN Rtt Rs0 Rs16 Rs47 F9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in SHF1; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SEPs9 SEPsA Edsc Rdsc ET EN Rtt Rs0 Rs16 Rs47 S9; unfold hideP in *; lia | unfold hideP in *; lia]];
    apply (rw_cells_transport bosegs W ma mb) in P176a; [| exact MUq| exact WMq| cbn [disjoint_from cells_size csize Nat.add length]; first [clear - SP9 Edsc Rdsc ET EN Rtt Rs0 Rs16 Rs47 LO LOs; unfold hideP in *; lia | unfold hideP in *; lia]] end.
  clear MUq WMq.
  unfold bt4_slots in S256b. join2 P0a J8. join2 P0a P144a. join2 P0a P160a. join2 P0a P168a. join2 P0a P176a. join2 P0a P192a. join2 P0a P208a. join2 P0a G216. join2 P0a S256b. join2 P0a J352. join2 P0a P368a.
  unfold al4R.
  lazymatch type of GD2 with rw_cells _ _ _ [CB 7 ?k0; _; _; _; _; CB 4 ?k1; _; _; _; _; _; CB 2 ?k2; _; CB 4 ?k3; _; _; CB 4 ?k4; _] =>
  lazymatch type of E4 with _ = bt_upd _ _ ?fc4 ?dl4 ?hp4 1 ?hm4 ?dp4 _ ?ol2 ?sl2 ?mc2 =>
  lazymatch goal with |- evt _ _ (MS (mkR _ _ _ _ ?v5 ?v6 ?v7 _ _ _ _ ?v12 ?v13 _ _ ?v16 ?v17 _ _ _ _ (wz ?nd) ?v23 _ _ _ _ ?v28 ?v29 ?v30 ?v31) _ _ _ _ ?mm _) =>
    apply evt_done; unfold btA_mid_post;
    exists v5, v6, v7, v12, v13, v16, v17, v23, v28, v29, v30, v31; exists fc4, dl4, hp4, dp4, hm4, mc2, ol2, sl2, nd, k0, k1, k2, k3, k4, js4, j8, j352;
    exists mm end end end.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK4|].
  split; [unfold btA_slots, g216_slots, bt4_slots; cbn [app]; unfold bt4_slots in P0a; exact P0a|].
  split; [unfold btF_hdr; exact HDR1|]. split; [unfold btF_sh0; exact SHF1|].
  split; [exact ARR4|]. split; [exact HPA4|]. split; [exact DPA4|]. split; [exact GC5|]. split; [unfold bD_cells; exact GD2|]. split; [exact Gdsc3|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [qlia|].
  split; [exact RHP7|]. split; [exact RDL7|]. split; [assumption|]. split; [assumption|]. split; [qlia|]. split; [qlia|].
  split; [exact OK1|]. split; [exact OK23|]. split; [exact LEN15| exact EBT].
Qed.
End REST.
