(* SPDX-License-Identifier: MIT *)
(** * GzUC3.UBrVsnprintf — U6: musl's vsnprintf as [GzU.UGzVprintf.vsn_call_u] at the U instance,
    from projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/BrVsnprintf.v

    [br_vsn_call_u]: [vsn_call_u] at GzUInst.UEnv's [genv] / [gframe], for any gz model whose
    [gvsnprintf] is [GzVsOf.gvs_of FPP_gz] (U/F_fpglue's), from the [U.F_vsnprintf_sn.vsnprintf_sn_proof]
    (musl's vsnprintf at 0x2e2c4 on gzio's UBSan image: musl is not instrumented, so the code is the plain build's
    moved by 0x3538), at the harness's five calls ([GzPrintf.vsn_shape]).  projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzC3/BrVsnprintf's argument, line for line, at
    [usegs]: "%f" takes U/F_fpglue's [fpcalls_snf] (the fmt_fp contract, GzFPU's walks of fmt_fp and the binary128
    soft float on the UBSan image); printf's count by P/Printf_count and GzUC3/FpCountF; after the call [genv] and
    [gframe] come back by [UEnv.g_own_write].  The stack budget: [VSN_DEPTH] (5856) at most [vsn_stk]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Layout Printf_lib Drv_kit F_vfprintf F_printf_iface F_vsnprintf_sn
  F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Printf_count.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UEnv UMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUC3 Require GzPf80 FpCountF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFPU.P Require F_printf_snfp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UGzVprintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Common Require SoftFloat.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* U's printf chain, by full name: GzFPU (which F_fpglue requires) has files of the same short names *)
Module PL := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.Layout.
Module PLib := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.Printf_lib.
Module PDK := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.Drv_kit.
Module PVF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.F_vfprintf.
Module PFI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.F_printf_iface.
Module PVS := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.F_vsnprintf_sn.
Module PFG := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U.F_fpglue.
Module PC := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P.Printf_count.
Module CSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Common.SoftFloat.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzFPU.P.F_printf_snfp.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation FPP := PFG.FPP_gz.

(* ------------------------------------------------------------------------- *)
(* printf's model at the five shapes                                         *)
(* ------------------------------------------------------------------------- *)

(** printf's first pass bounds a text with no '%' by INT_MAX. *)
Lemma pass1_lit : forall l, Forall (fun c => 0 < c < 256 /\ c <> 37) l -> pass1_ok (l ++ [0]) = true ->
  zlength l <= INT_MAX.
Proof.
  intros l F P. unfold pass1_ok in P.
  rewrite GzPf80.lit_run_text in P by (eapply Forall_impl; [| exact F]; intros c [[H1 _] H2]; lia).
  apply andb_prop in P. destruct P as [P _]. apply Z.leb_le in P. exact P.
Qed.

(** A text with no '%' makes no fmt_fp call. *)
Lemma fp_calls_text : forall l, Forall (fun c => c <> 0 /\ c <> 37) l ->
  fp_calls (length (l ++ [0])) (l ++ [0]) [] = [].
Proof.
  intros l H. destruct l as [|c0 rest]; [reflexivity|].
  inversion H as [|a' l' [Hc0 Hc37] Hl]; subst.
  rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [fp_calls app].
  rewrite (proj2 (Z.eqb_neq c0 0) Hc0).
  change (c0 :: rest ++ [0]) with ((c0 :: rest) ++ [0]). rewrite (GzPf80.lit_run_text (c0 :: rest) H).
  replace (0 <? zlength (c0 :: rest)) with true by (symmetry; apply Z.ltb_lt; unfold zlength; cbn [length]; lia).
  rewrite GzPf80.skipn_len_app. cbn [length]. reflexivity.
Qed.

(** fmt_fp's count is its text's length for "%f" of a promoted float (GzUC3/FpCountF.fpf_len, at the pieces
    function's names). *)
Lemma fpf_len_gz : forall d txt r, PSF.promoted_double d -> FPP (CSF.f128_of_d d) 0 (-1) 0 102 = Some (txt, r) ->
  r = zlength txt.
Proof.
  intros d txt r PD E. unfold PFG.FPP_gz in E. rewrite GzPf80.f128_of_d_same in E.
  exact (FpCountF.fpf_len d txt r PD E).
Qed.

Section Model.
(** The count of "%f" (the lemma above; a hypothesis here, so that the model facts do not depend on how). *)
Hypothesis FPF_len : forall d txt r, PSF.promoted_double d -> FPP (CSF.f128_of_d d) 0 (-1) 0 102 = Some (txt, r) ->
  r = zlength txt.

(** At the five shapes: printf's pieces of the call, their count is the text's length, and every fmt_fp call is
    "%f" of a promoted float. *)
Lemma vsn_model : forall fmt args out, vsn_shape fmt args -> Forall (fun c => 0 < c < 256) fmt ->
  pass1_ok (fmt ++ [0]) = true -> gvs_of FPP fmt args = Some out ->
  exists ps r, printf_pieces_f FPP (fmt ++ [0]) (map gz_parg args) = Some (ps, r) /\ concat ps = out
    /\ r = zlength out /\ Forall PSF.fpc_f (fp_calls (length (fmt ++ [0])) (fmt ++ [0]) (map gz_parg args)).
Proof.
  intros fmt args out HSH HF HP HG. unfold gvs_of in HG.
  destruct (printf_pieces_f FPP (fmt ++ [0]) (map gz_parg args)) as [[ps r]|] eqn:PP; [| discriminate].
  injection HG as <-. exists ps, r. split; [reflexivity|]. split; [reflexivity|].
  destruct HSH as [([-> | ->] & v & ->) | [(-> & md & a & ->) | [(-> & s & ->) | (NP & ->)]]].
  - (* "%d" *)
    split; [| cbn; constructor].
    cbn [app map gz_parg] in PP. rewrite GzPf80.pp_D, GzPf80.conv_D in PP.
    destruct (INTMAX_MAX <? v mod 2 ^ 64);
      destruct (int_pieces _ _ _ _ _ _ _ _) as [[ps1 c]|] eqn:E; try discriminate;
      injection PP as <- <-; apply PC.int_pieces_len_c in E; try (left; reflexivity);
      cbn [concat app]; rewrite app_nil_r; lia.
  - (* "%c" *)
    split; [| cbn; constructor].
    cbn [app map gz_parg] in PP. rewrite GzPf80.pp_C, GzPf80.conv_C in PP.
    destruct (tail_pieces _ _ _ _ _ _) as [[ps1 c]|] eqn:E; [| discriminate].
    injection PP as <- <-. apply PC.tail_pieces_len_c in E; [| left; reflexivity].
    cbn [concat app]. rewrite app_nil_r. lia.
  - (* "%f" *)
    cbn [app map gz_parg] in PP. rewrite GzPf80.pp_F, GzPf80.conv_F in PP.
    destruct (FPP (CSF.f128_of_d _) 0 (-1) 0 102) as [[o c]|] eqn:E; [| discriminate].
    destruct ((c <? 0) || (INT_MAX <? c)); [discriminate|].
    injection PP as <- <-.
    assert (PD : PSF.promoted_double (fst (fp_convert fmt_single fmt_double md a))) by (exists md, a; reflexivity).
    split.
    + rewrite (FPF_len _ _ _ PD E). cbn [concat app]. rewrite !app_nil_r. reflexivity.
    + cbn. constructor; [| constructor].
      exists (fst (fp_convert fmt_single fmt_double md a)). split; [exact PD|].
      split; [apply GzPf80.f128_of_d_same|]. repeat split.
  - (* "%s" *)
    split; [| cbn; constructor].
    cbn [app map gz_parg] in PP. rewrite GzPf80.pp_S, GzPf80.conv_S in PP.
    destruct (INT_MAX <=? zlength s); [discriminate|].
    destruct (tail_pieces _ _ _ _ _ _) as [[ps1 c]|] eqn:E; [| discriminate].
    injection PP as <- <-. apply PC.tail_pieces_len_c in E; [| left; reflexivity].
    cbn [concat app]. rewrite app_nil_r. lia.
  - (* a text with no '%' *)
    assert (TX : Forall (fun c => c <> 0 /\ c <> 37) fmt).
    { apply Forall_forall. intros x Hx. rewrite Forall_forall in HF, NP.
      pose proof (HF x Hx). pose proof (NP x Hx). split; lia. }
    assert (TX' : Forall (fun c => 0 < c < 256 /\ c <> 37) fmt).
    { apply Forall_forall. intros x Hx. rewrite Forall_forall in HF, NP. split; [exact (HF x Hx) | exact (NP x Hx)]. }
    pose proof (pass1_lit fmt TX' HP) as LI.
    cbn [map] in PP |- *. rewrite (GzPf80.pp_text FPP fmt TX LI) in PP. injection PP as <- <-.
    split.
    + destruct fmt as [|c0 rest]; [reflexivity|]. cbn [concat]. rewrite app_nil_r. reflexivity.
    + rewrite (fp_calls_text fmt TX). constructor.
Qed.
End Model.

(* ------------------------------------------------------------------------- *)
(* The destination after the call                                            *)
(* ------------------------------------------------------------------------- *)

(** The text's first k bytes, a NUL, then the rest of the old bytes. *)
Lemma vsn_dst_bytes : forall (bs out : list Z) k, (k <= length out)%nat ->
  firstn k (map (Z_to_bv 8) out) ++ Z_to_bv 8 0 :: skipn (S k) (gz_bytes bs)
  = gz_bytes (lput bs 0 (firstn k out ++ [0])).
Proof.
  intros bs out k Hk. unfold lput, gz_bytes. change (Z.to_nat 0) with 0%nat. cbn [firstn app Nat.add].
  assert (L : length (firstn k out ++ [0]) = S k) by (rewrite length_app, length_firstn; cbn [length]; lia).
  rewrite L. rewrite !map_app, firstn_map, skipn_map. cbn [map app]. rewrite <- app_assoc. reflexivity.
Qed.

(** Three byte cells as one array. *)
Lemma cells3_u8arr : forall m A k X b j Y, rw_cells usegs m A [CB k X; C1 b; CB j Y] ->
  u8arr usegs m A (X ++ b :: Y).
Proof.
  intros m A k X b j Y [[W B] WA]. cbn [cells_bytes cbytes app] in B. rewrite app_nil_r in B.
  destruct W as (WX & _ & WY & _). cbn [cell_wf] in WX, WY.
  split; [exact B|].
  replace (Z.of_nat (length (X ++ b :: Y))) with (Z.of_nat (cells_size [CB k X; C1 b; CB j Y])); [exact WA|].
  cbn [cells_size csize]. rewrite length_app. cbn [length]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The va slots                                                              *)
(* ------------------------------------------------------------------------- *)

(** The va slots' arguments as printf_core's, in vsnprintf's frame at [q]: a "%s" string at or above [q] is apart
    from the FILE, the buffer and the va_list cell vsnprintf keeps below [q]. *)
Lemma vargs_args_ok : forall m lo q slots args, vargs_ok usegs m q slots args -> 0 < q ->
  PFI.args_ok (q - 304) (q - 304 - 352) 80 m lo q (q - 304 - PVF.VF_FRAME) slots (map gz_parg args).
Proof.
  intros m lo q slots args. revert slots. induction args as [|a args IH]; intros slots H Hq; [destruct slots; exact I|].
  destruct slots as [|w ws]; [destruct H|]. destruct H as [Ha Hr].
  cbn [map PFI.args_ok]. split; [| exact (IH ws Hr Hq)].
  destruct a as [v|b|s]; cbn [gz_parg PFI.arg_ok varg_ok] in Ha |- *.
  - unfold in_int in Ha. exact Ha.
  - exact Ha.
  - destruct Ha as (sl & HB & HF & HK & HS). exists sl.
    replace (PLib.zb s ++ Z_to_bv 8 0 :: sl) with (gz_bytes (s ++ [0]) ++ sl)
      by (unfold gz_bytes, PLib.zb; rewrite map_app, <- app_assoc; reflexivity).
    split; [exact HB|]. split; [exact HF|]. unfold zlen, zlength in *. unfold PVF.VF_FRAME.
    repeat split; lia.
Qed.

(** ... and apart from the destination's first byte. *)
Lemma vargs_args_off : forall m q slots args D, vargs_ok usegs m q slots args -> D + 1 <= q ->
  PVS.args_off D slots (map gz_parg args).
Proof.
  intros m q slots args D. revert slots. induction args as [|a args IH]; intros slots H HD; [destruct slots; exact I|].
  destruct slots as [|w ws]; [destruct H|]. destruct H as [Ha Hr].
  cbn [map PVS.args_off]. split; [| exact (IH ws Hr HD)].
  destruct a as [v|b|s]; cbn [gz_parg PVS.arg_off]; [exact I | exact I |].
  cbn [varg_ok] in Ha. destruct Ha as (sl & _ & _ & _ & HS). right. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The contract                                                              *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS IS : Type}.
Variable gops : gz_ops (@M GSt) gptr DS IS.
(** The gz model's vsnprintf is the instance's, and its return the monad's. *)
Hypothesis HVS : forall fmt args, gvsnprintf gops fmt args = gvs_of FPP fmt args.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable vsn_stk : Z.
Hypothesis Hstk : PVS.VSN_DEPTH <= vsn_stk.

Theorem br_vsn_call_u : vsn_call_u gops gaddr genv gframe vsn_stk.
Proof.
  unfold vsn_call_u, call_contract.
  intros O D n Fm VA bs fmt slots args out Kx Hn HB HG HSH HO (p & k & Pin & Pk0 & Pk1) DJ KXO.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (HU & -> & -> & HFI & -> & -> & (VAA & QVA & VOK)) Hlo Hsp Hfc.
  rewrite gret_mret. apply implM_ret. change (gzio_xcallee_pc_u XVsnprintf) with 0x2edcc.
  pose proof Henv as (HP & _ & _ & SPB & B62 & ST & LOSP & LOC & LOG & _ & _ & MI & _).
  (* the destination's block: below lo, below the image or above it *)
  destruct (genv_block c s m O sp tp lo (oblock (p, k)) Henv ltac:(apply in_or_app; left; apply in_map; exact Pin))
    as (Q0 & Q1 & Q2 & Q3).
  change (blk_addr (oblock (p, k))) with (gaddr p) in Q0, Q2, Q3. change (blk_size (oblock (p, k))) with k in Q1, Q2, Q3.
  unfold PL.GLOBALS_TOP in Q3.
  (* the destination, whole: its old bytes, writable *)
  pose proof (rw_cells_of_u8arr usegs m D (gz_bytes bs) HU) as DST.
  assert (LB : length (gz_bytes bs) = Z.to_nat n) by (unfold gz_bytes, zlen in *; rewrite length_map; lia).
  rewrite LB in DST.
  (* the format *)
  assert (FNZ : Forall (fun c => 0 < c < 256) fmt) by (destruct HFI as [(_ & H & _) | (_ & H & _)]; exact H).
  assert (FP1 : pass1_ok (fmt ++ [0]) = true) by (destruct HFI as [(_ & _ & _ & _ & H) | (_ & _ & _ & _ & _ & H)]; exact H).
  assert (FB : bytes_at usegs m Fm (gz_bytes (fmt ++ [0])) /\ 65536 <= Fm
               /\ PFI.fmt_ok Fm (zlength (fmt ++ [0])) VA).
  { assert (LZ : zlength (fmt ++ [0]) = zlen fmt + 1) by (unfold zlength, zlen; rewrite length_app; cbn [length]; lia).
    rewrite LZ. unfold PFI.fmt_ok.
    destruct HFI as [(RO & _ & L1 & L2 & _) | (BY & _ & L1 & L2 & L3 & _)].
    - unfold FMT_LO, FMT_HI in L1, L2. split; [| split; [lia | left; lia]].
      apply ro_bytes_at; [exact MI | lia | | exact RO]. unfold gz_bytes, zlen in *. rewrite length_map, length_app.
      cbn [length]. lia.
    - unfold FMT_LO in L1. split; [exact BY|]. split; [lia|]. right. lia. }
  destruct FB as (FBY & FA0 & FOK).
  (* the model *)
  rewrite HVS in HG.
  destruct (vsn_model fpf_len_gz fmt args out HSH FNZ FP1 HG) as (ps & r & PP & Eout & Er & FPC).
  subst out.
  pose proof (bv_unsigned_in_range 64 sp) as Rq. unfold bv_modulus in Rq.
  unfold PL.GLOBALS_TOP in LOG.
  pose proof (bytes_at_bound _ _ _ _ VAA) as VAB. rewrite u64s_length in VAB.
  eapply evt_mono.
  { pose proof (PVS.vsnprintf_sn_proof FPP ra sp gp tp t0 t1 t2 s0 s1 (wz D) (wz n) (wz Fm) (wz VA)
                  a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m D n Fm VA (gz_bytes bs) (fmt ++ [0])
                  slots (map gz_parg args) ps r lo rr_guard) as VSN.
    cbv zeta in VSN. apply VSN; clear VSN.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact DST.
    - lia.
    - unfold PL.GLOBALS_TOP. lia.
    - lia.
    - exact FBY.
    - apply Forall_app. split; [| constructor; [lia | constructor]].
      apply Forall_forall. intros x Hx. pose proof (proj1 (Forall_forall _ _) FNZ x Hx). cbv beta in *. lia.
    - exact FP1.
    - exact VAA.
    - exact (vargs_args_ok m lo (bv_unsigned sp) slots args VOK ltac:(lia)).
    - exact (vargs_args_off m (bv_unsigned sp) slots args D VOK ltac:(lia)).
    - exact PP.
    - unfold PFI.SN_CAP, SN_TEXT_MAX, zlen, zlength in *. lia.
    - apply PFG.fpcalls_snf. exact FPC.
    - exact ST.
    - unfold PVS.VSN_DEPTH in *. lia.
    - unfold PL.GLOBALS_TOP. lia.
    - lia.
    - exact (PDK.RHEAP_ssp _ _ _ HP).
    - exact MI.
    - exact Hfc.
    - exact FA0.
    - exact FOK.
    - exact QVA.
    - unfold zlength. lia. }
  (* the post: genv and gframe by g_own_write, Kx kept, the count and the window *)
  intros ms' POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & Ft & fc' & m' & -> & MU & WM
                    & MI' & FRM' & _ & ST' & DST' & _).
  assert (PIV : In (gaddr p, gaddr p + k) (fp_of gaddr O))
    by exact (in_map (fun pn => (gaddr (fst pn), gaddr (fst pn) + snd pn)) _ _ Pin).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of gaddr O) m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [H1 H2]. cbn [outside].
    pose proof (outside_mem _ _ _ _ PIV H2) as H3. split; [exact H1| split; [lia | exact I]]. }
  destruct (g_own_write c s m m' O sp tp lo Henv MUo WM MI') as [Henv' Hfr'].
  unfold gz_post.
  exists u0, u1, u2, (Z_to_bv 64 r), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, Ft, fc', m'.
  split; [reflexivity|]. split; [exact FRM'|]. split; [exact Henv'|]. split; [exact Hfr'|].
  split.
  - apply (munch_keeps usegs [(lo, bv_unsigned sp); (D, D + n)] Kx m m' MU WM).
    intros x Hx. destruct (not_outside_in _ _ Hx) as (l & h & Hlh & Hx').
    unfold disj_all in DJ. rewrite Forall_forall in KXO, DJ.
    destruct (KXO (l, h) Hlh) as (p' & k' & Pin' & L1 & L2). pose proof (DJ (l, h) Hlh) as DJl.
    cbn [fst snd disjoint_from] in L1, L2, DJl.
    destruct (genv_block c s m O sp tp lo (oblock (p', k')) Henv ltac:(apply in_or_app; left; apply in_map; exact Pin'))
      as (_ & _ & Q2' & _).
    change (blk_addr (oblock (p', k'))) with (gaddr p') in Q2'. change (blk_size (oblock (p', k'))) with k' in Q2'.
    cbn [outside]. split; [lia| split; [lia | exact I]].
  - split; [rewrite GzLeaf.gzw_wz; f_equal; exact Er|].
    change (zlen (concat ps)) with (zlength (concat ps)).
    rewrite (Z.min_comm (zlength (concat ps)) (n - 1)).
    apply cells3_u8arr in DST'.
    change (PLib.zb (concat ps)) with (map (Z_to_bv 8) (concat ps)) in DST'.
    rewrite (vsn_dst_bytes bs (concat ps)) in DST' by (unfold zlength in *; lia).
    exact DST'.
Qed.

End WithCeiling.
