(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*        cap29 (          ,           s2): the round trip's input cap 2^29 (srl 0x1d at        ) in place of gzio-asan's 2^26 *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/D_trdefs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta bf8d1223ed6a47c7ae3ef7abbcb2a091 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.Exec ubsan_halts.Lib.Tac Asan.Lib.ImageA ubsan_halts.Lib.Nodes Asan.Lib.RzCPS
  Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim Asan.Spec.Canon
  ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trpro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.A.D_trwalk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition tr_live (plen owned buf cap : Z) : list (Z * Z) := (if plen =? 0 then [] else [(owned, plen)]) ++ [(buf, cap)].

Lemma zeros_out_snoc : forall k, zeros_out k ++ [48; 10] = zeros_out (S k).
Proof.
  intros k. unfold zeros_out. induction k as [|k IH]; [reflexivity|].
  change (concat (repeat [48; 10] (S k))) with ([48; 10] ++ concat (repeat [48; 10] k)).
  change (concat (repeat [48; 10] (S (S k)))) with ([48; 10] ++ concat (repeat [48; 10] (S k))).
  rewrite <- app_assoc, IH. reflexivity.
Qed.

Lemma emit0_next_lines : forall j, emit0_next (so_lines j) = so_lines (S j).
Proof. intros j. unfold emit0_next, so_lines. cbn. f_equal. apply zeros_out_snoc. Qed.

Section XSusp.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).

Definition XSUSP (m : mem) : Prop :=
  exists (m0 : mem) (v : byte), XENV m0 /\ agree_on (fun x => in_ranges XENV_FP x /\ x <> IN_CB) m0 m /\ rw_cells asegs m IN_CB [C1 v].

Hypothesis XTR : tr_xenv XENV XENV_FP.

Lemma XSUSP_loc : fp_local XENV_FP XSUSP.
Proof using XTR.
  destruct XTR as (_ & _ & _ & INFP).
  intros m m' (m0 & v & X0 & AG & IC) AG'. exists m0, v. split; [exact X0|]. split.
  - intros a (Ha & Hn). rewrite (AG' a Ha). exact (AG a (conj Ha Hn)).
  - apply (rw_cells_agree_nw asegs m m' _ _ IC). intros a Ha. apply AG'. cbn [cells_size csize Nat.add] in Ha.
    destruct INFP as (lo & hi & Hin & Hlh). exists lo, hi. split; [exact Hin| lia].
Qed.

Lemma XSUSP_of_XENV : forall m, XENV m -> XSUSP m.
Proof using XTR.
  destruct XTR as (_ & INCB & _ & _). intros m X. exists m, (Z_to_bv 8 0). split; [exact X|]. split; [intros a _; reflexivity| exact (INCB m X)].
Qed.

Definition agree_xs (m m' : mem) : Prop := agree_on (fun x => in_ranges XENV_FP x /\ x <> IN_CB) m m'.

Lemma XSUSP_set : forall m m' v', XSUSP m -> agree_xs m m' -> rw_cells asegs m' IN_CB [C1 v'] -> XSUSP m'.
Proof.
  intros m m' v' (m0 & v & X0 & AG & IC) AG' IC'. exists m0, v'. split; [exact X0|]. split; [| exact IC'].
  intros a Ha. rewrite (AG' a Ha). exact (AG a Ha).
Qed.

Lemma XSUSP_set_XENV : forall m m' v', XENV m -> agree_xs m m' -> rw_cells asegs m' IN_CB [C1 v'] -> XSUSP m'.
Proof using XTR. intros m m' v' X AG' IC'. exact (XSUSP_set m m' v' (XSUSP_of_XENV m X) AG' IC'). Qed.

Lemma XENV_of_XSUSP : forall m m', XSUSP m -> agree_xs m m' -> rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENV m'.
Proof using XTR.
  destruct XTR as (_ & _ & RES & _). intros m m' (m0 & v & X0 & AG & IC) AG' IC'.
  apply (RES m0 m' X0); [| exact IC']. intros a Ha. rewrite (AG' a Ha). exact (AG a Ha).
Qed.

Lemma XSUSP_incb : forall m, XSUSP m -> exists v, rw_cells asegs m IN_CB [C1 v].
Proof. intros m (m0 & v & _ & _ & IC). exists v. exact IC. Qed.

Definition XCB (m : mem) : Prop := XSUSP m /\ rw_cells asegs m IN_CB [C1 (Z_to_bv 8 1)] /\ atx2 m.

Lemma XCB_loc : fp_local XENV_FP XCB.
Proof using XTR.
  pose proof XTR as ((_ & XATX) & _ & _ & INFP).
  intros m m' (XS & IC & AT) AG. split; [exact (XSUSP_loc m m' XS AG)|]. split.
  - apply (rw_cells_agree_nw asegs m m' _ _ IC). intros a Ha. apply AG. cbn [cells_size csize Nat.add] in Ha.
    destruct INFP as (lo & hi & Hin & Hlh). exists lo, hi. split; [exact Hin| lia].
  - apply (atx2_agree m m' AT). intros a Ha. apply AG. exact (XATX _ Ha).
Qed.
End XSusp.

Section ClxX.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Lemma CLX_xagree : forall (XE XE' : mem -> Prop) so m m',
  CLX OUT_rep ERR_rep XE LIB so m ->
  agree_on (fun x => 0x10000 <= x < SEGTOP_A /\ ~ in_ranges XENV_FP x) m m' -> wmono asegs m m' -> XE' m' ->
  CLX OUT_rep ERR_rep XE' LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img.
  intros XE XE' so m m' (H1 & H2 & H3 & H4 & (g & SG) & (v & ER) & RS & (l & LT)) AG WM X'.
  assert (AIO : forall a : word, in_ranges IO_FP (bv_unsigned a) -> m' a = m a).
  { intros a Ha. apply AG. split; [exact (client_static_range _ (proj1 (IO_img _ Ha)))|].
    intros Hx. exact (not_in_ranges_of_outside _ _ (proj1 (proj2 (proj2 (XENV_img _ Hx)))) Ha). }
  assert (ALIB : forall a : word, in_ranges LIB_FP (bv_unsigned a) -> m' a = m a).
  { intros a Ha. apply AG. split; [exact (client_static_range _ (proj1 (LIB_img _ Ha)))|].
    intros Hx. exact (not_in_ranges_of_outside _ _ (proj2 (proj2 (proj2 (XENV_img _ Hx)))) Ha). }
  assert (ADRV : forall P : Z -> Prop, (forall x, P x -> drv_cell x) -> agree_on P m m').
  { intros P HP a Ha. apply AG. split; [exact (client_static_range _ (drv_cell_static _ (HP _ Ha)))|].
    intros Hx. exact (proj1 (proj2 (XENV_img _ Hx)) (HP _ Ha)). }
  split; [exact (OUT_loc so m m' H1 AIO)|]. split; [exact (ERR_loc m m' H2 AIO)|]. split; [exact X'|]. split; [exact (LIB_loc m m' H4 ALIB)|].
  split; [exists g; apply (ro_cells_agree asegs m m' _ _ SG); apply ADRV; intros x Hx; cbn [cells_size csize Nat.add] in Hx;
          unfold drv_cell; right; left; lia|].
  split; [exists v; apply (rw_cells_agree asegs m m' _ _ ER); [| exact WM]; apply ADRV; intros x Hx; cbn [cells_size csize Nat.add] in Hx;
          unfold drv_cell; left; lia|].
  split; [apply (stk_agree asegs m m' _ _ RS); [| exact WM]; apply ADRV; intros x Hx; cbv beta in Hx; unfold drv_cell; right; right; left; lia|].
  exists l. apply (rw_cells_agree asegs m m' _ _ LT); [| exact WM]. apply ADRV. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
  unfold drv_cell. right; right; right. lia.
Qed.

Lemma CLX_xcall : forall so m m' lo hi,
  CLX OUT_rep ERR_rep XENV LIB so m -> munch ((lo, hi) :: XENV_FP) m m' -> wmono asegs m m' -> SEGTOP_A <= lo -> XENV m' ->
  CLX OUT_rep ERR_rep XENV LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img.
  intros so m m' lo hi H MU WM LO X'. apply (CLX_xagree XENV XENV so m m' H); [| exact WM| exact X'].
  apply (agree_of_munch _ _ _ _ MU). intros x (Hx & Hn). cbn [outside]. split; [lia|]. apply outside_of_not_in_ranges'. exact Hn.
Qed.

Definition agree_ximg (m m' : mem) : Prop := agree_on (fun x => 0x10000 <= x < SEGTOP_A /\ x <> IN_CB) m m'.

Lemma agree_ximg_of_munch : forall W m m', munch W m m' -> (forall x, 0x10000 <= x < SEGTOP_A -> x <> IN_CB -> outside W x) ->
  agree_ximg m m'.
Proof. intros W m m' MU HW. apply (agree_of_munch _ _ _ _ MU). intros x (Hx & Hn). exact (HW x Hx Hn). Qed.

Lemma agree_xs_of_ximg : forall m m', agree_ximg m m' -> agree_xs XENV_FP m m'.
Proof using XENV_img.
  intros m m' AG a (Ha & Hn). apply AG. split; [exact (client_static_range _ (proj1 (XENV_img _ Ha)))| exact Hn].
Qed.

Lemma CLX_susp : forall so m m' v,
  CLX OUT_rep ERR_rep XENV LIB so m -> agree_ximg m m' -> wmono asegs m m' -> rw_cells asegs m' IN_CB [C1 v] ->
  CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  intros so m m' v H AG WM IC. pose proof XTR as (_ & _ & _ & INFP).
  apply (CLX_xagree XENV _ so m m' H); [| exact WM| exact (XSUSP_set_XENV XENV XENV_FP XTR m m' v (proj1 (proj2 (proj2 H))) (agree_xs_of_ximg m m' AG) IC)].
  intros a (Ha & Hn). apply AG. split; [exact Ha|]. intros E. apply Hn. rewrite E. exact INFP.
Qed.

Lemma CLX_resume : forall so m m',
  CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m -> agree_ximg m m' -> wmono asegs m m' ->
  rw_cells asegs m' IN_CB [C1 (Z_to_bv 8 0)] -> CLX OUT_rep ERR_rep XENV LIB so m'.
Proof using OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  intros so m m' H AG WM IC. pose proof XTR as (_ & _ & _ & INFP).
  apply (CLX_xagree _ XENV so m m' H); [| exact WM| exact (XENV_of_XSUSP XENV XENV_FP XTR m m' (proj1 (proj2 (proj2 H))) (agree_xs_of_ximg m m' AG) IC)].
  intros a (Ha & Hn). apply AG. split; [exact Ha|]. intros E. apply Hn. rewrite E. exact INFP.
Qed.

Lemma XSUSP_loc' : fp_local XENV_FP (XSUSP XENV XENV_FP).
Proof using XTR. exact (XSUSP_loc XENV XENV_FP XTR). Qed.
End ClxX.

Section TrDefs.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.

Definition TCTX (XE : mem -> Prop) (Σ : rts RT) (so : stdout_st) (usp buf cap plen d owned : Z) (payload : list byte)
    (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word) (m : mem) : Prop :=
  ART RT Σ m /\ mem_inv asegs m /\ CLX OUT_rep ERR_rep XE LIB so m
  /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ tr_frame m (usp - 80) (Z_to_bv 64 RET_TR) x0 x1 x2 x3 x4 x5 x6 x7
  /\ stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 160)
  /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
  /\ (exists lk, rt_live RT Σ = lk ++ tr_live plen owned buf cap /\ forall p n, In (p, n) lk -> 0 < n) /\ rt_frames RT Σ = []
  /\ plen = Z.of_nat (length payload) /\ plen < 2^29 /\ bytes_at asegs m d payload
  /\ (plen = 0 -> d = TR_EMPTY /\ owned = 0) /\ (0 < plen -> d = owned) /\ 0 < cap /\ usp + 16 <= USTACK_TOP /\ rt_vsh RT Σ = [].

Definition TLOOP (pl : list Z) (k : Z) (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FUZZ) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 d) (Z_to_bv 64 plen) a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_fuzz m)) c
    /\ TCTX (XSUSP XENV XENV_FP) Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m
    /\ 1 <= k <= 4 /\ k * FUZZ_COST <= rt_credit RT Σ
    /\ Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * k <= 10
    /\ pl = map bv_unsigned payload /\ rw_cells asegs m IN_CB [C1 (Z_to_bv 8 1)] /\ atx2 m.

Definition TFREE (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 x6 x7 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (plen d owned : Z) (payload : list byte)
         (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (entry_st (Z_to_bv 64 RET_FREE) (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d)
             (Z_to_bv 64 owned) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 0)
             (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m)) c
    /\ TCTX XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m.

Definition TRET (so : stdout_st) (usp buf cap : Z) (x0 x1 x2 x3 x4 x5 : word) (c : config) : Prop :=
  exists (Σ : rts RT) (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (c0 c1 c2 c3 c4 c5 c6 c7 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
    ASTA RT Σ (PMfd fds0 fs)
      (eq (MS (mkR (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x174)%Z)) (Z_to_bv 64 (usp - 80)) gp (Z_to_bv 64 TP_A) t0 t1 t2 x0 x1 (Z_to_bv 64 0)
                   a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (symaddr (Symbols.Asan.s_main + 0x174)%Z)) fc None m (seg_rom asegs))) c
    /\ ART RT Σ m /\ mem_inv asegs m /\ CLX OUT_rep ERR_rep XENV LIB so m
    /\ main_frame m usp c0 c1 c2 c3 c4 c5 c6 c7 /\ stk asegs m (rt_sp0 RT Σ - ASTK) (usp - 80)
    /\ usp mod 16 = 0 /\ rt_sp0 RT Σ - ASTK + 0x100000 <= usp /\ usp <= rt_sp0 RT Σ /\ 0x7fff80000000 <= rt_sp0 RT Σ
    /\ In (buf, cap) (rt_live RT Σ) /\ rt_frames RT Σ = [] /\ usp + 16 <= USTACK_TOP.

Lemma TCTX_in_owned : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> plen <> 0 ->
  In (owned, plen) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & _) & _) NZ.
  rewrite LV. apply in_or_app. right. unfold tr_live. rewrite (proj2 (Z.eqb_neq plen 0) NZ). left. reflexivity.
Qed.

Lemma TCTX_in_buf : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m -> In (buf, cap) (rt_live RT Σ).
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & _) & _).
  rewrite LV. apply in_or_app. right. unfold tr_live. apply in_or_app. right. left. reflexivity.
Qed.

Lemma TCTX_live_pos : forall XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m,
  TCTX XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  forall p n, In (p, n) (rt_live RT Σ) -> 0 < n.
Proof.
  intros until m. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (lk & LV & LKP) & _ & PL & _ & _ & _ & _ & CAP0 & _) p n Hin.
  rewrite LV in Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP p n Hin)|].
  unfold tr_live in Hin. destruct (Z.eqb_spec plen 0) as [E|E]; cbn [app In] in Hin.
  - destruct Hin as [Hin|[]]. injection Hin as <- <-. exact CAP0.
  - destruct Hin as [Hin|[Hin|[]]]; injection Hin as <- <-; [| exact CAP0]. pose proof (Zle_0_nat (length payload)). lia.
Qed.

End TrDefs.

Section TrTransport.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable LIB : mem -> Prop.
Hypothesis AF : art_facts RT.

Lemma tr_frame_agree : forall m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7, tr_frame m sp ra x0 x1 x2 x3 x4 x5 x6 x7 ->
  agree_on (fun x => sp - 80 <= x < sp) m m' -> wmono asegs m m' -> tr_frame m' sp ra x0 x1 x2 x3 x4 x5 x6 x7.
Proof.
  intros m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7 (junk & FR) AG WM. exists junk.
  apply (rw_cells_agree asegs m m' _ _ FR); [| exact WM]. eapply agree_sub; [exact AG|]. intros x Hx.
  cbn [cells_size csize Nat.add] in Hx. cbv beta. lia.
Qed.

Lemma tr_frame_agree_nw : forall m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7, tr_frame m sp ra x0 x1 x2 x3 x4 x5 x6 x7 ->
  agree_on (fun x => sp - 80 <= x < sp) m m' -> tr_frame m' sp ra x0 x1 x2 x3 x4 x5 x6 x7.
Proof.
  intros m m' sp ra x0 x1 x2 x3 x4 x5 x6 x7 (junk & FR) AG. exists junk.
  apply (rw_cells_agree_nw asegs m m' _ _ FR). eapply agree_sub; [exact AG|]. intros x Hx.
  cbn [cells_size csize Nat.add] in Hx. cbv beta. lia.
Qed.

Lemma TCTX_agree : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m',
  TCTX RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> wmono asegs m m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_live RT Σ' = rt_live RT Σ -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTX RT OUT_rep ERR_rep LIB XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m'
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0 & VS0)
    ART1 MI1 WM ST1 ESP EVS ELV EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree m m' usp _ _ _ _ _ _ _ _ FR0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  split; [apply (tr_frame_agree m m' _ _ _ _ _ _ _ _ _ _ TF0); [eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia| exact WM]|].
  rewrite ESP, ELV, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|]. split; [exact LV|]. split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree asegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. rewrite EVS; exact VS0.
Qed.

Lemma TCTX_leak_nw : forall XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m' leaked,
  TCTX RT OUT_rep ERR_rep LIB XE Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  ART RT Σ' m' -> mem_inv asegs m' -> stk asegs m' (rt_sp0 RT Σ - ASTK) (usp - 160) ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ -> rt_live RT Σ' = leaked ++ rt_live RT Σ -> (forall p n, In (p, n) leaked -> 0 < n) -> rt_frames RT Σ' = [] ->
  CLX OUT_rep ERR_rep XE' LIB so' m' ->
  agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m' ->
  agree_on (fun x => d <= x < d + plen) m m' ->
  TCTX RT OUT_rep ERR_rep LIB XE' Σ' so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m'.
Proof using AF.
  intros XE XE' Σ Σ' so so' usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m' leaked
    (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & (lk & LV & LKP) & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0 & VS0)
    ART1 MI1 ST1 ESP EVS ELV LKP1 EFR CLX1 AGS AGD.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  split; [exact ART1|]. split; [exact MI1|]. split; [exact CLX1|].
  split; [apply (main_frame_agree_nw m m' usp _ _ _ _ _ _ _ _ FR0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  split; [apply (tr_frame_agree_nw m m' _ _ _ _ _ _ _ _ _ _ TF0); eapply agree_sub; [exact AGS|]; intros x Hx; cbv beta in *;
          unfold USTACK_TOP in *; lia|].
  rewrite ESP, EFR. split; [exact ST1|].
  split; [exact B16|]. split; [exact ULO|]. split; [exact USP0|]. split; [exact SPW|].
  split. { exists (leaked ++ lk). split; [rewrite ELV, LV, app_assoc; reflexivity|]. intros p n Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (LKP1 p n Hin)| exact (LKP p n Hin)]. }
  split; [reflexivity|].
  split; [exact PL|]. split; [exact PB|].
  split; [apply (bytes_at_agree asegs m m' _ _ BD); rewrite <- PL; exact AGD|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. rewrite EVS; exact VS0.
Qed.

End TrTransport.

Section TrLoop.
Variable RT : rt_sig.
Variable OUT_rep : stdout_st -> mem -> Prop.
Variable ERR_rep : mem -> Prop.
Variable IO_FP : list (Z * Z).
Variable XENV : mem -> Prop.
Variable XENV_FP : list (Z * Z).
Variable LIB : mem -> Prop.
Variable fs : Fs.
Hypothesis AF : art_facts RT.
Hypothesis OUT_loc : forall so, fp_local IO_FP (OUT_rep so).
Hypothesis ERR_loc : fp_local IO_FP ERR_rep.
Hypothesis LIB_loc : fp_local LIB_FP LIB.
Hypothesis IO_img : forall x, in_ranges IO_FP x -> client_static x /\ ~ drv_cell x /\ outside LIB_FP x.
Hypothesis XENV_img : forall x, in_ranges XENV_FP x -> client_static x /\ ~ drv_cell x /\ outside IO_FP x /\ outside LIB_FP x.
Hypothesis XTR : tr_xenv XENV XENV_FP.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, ASTK, USTACK_TOP, RT_STACK, FUZZ_STACK, FUZZ_COST, CREDIT_DRV, g_read_stage in *; lia.

Lemma tr_enter_loop : forall (pl : list Z) (k : Z) (so : stdout_st) (Σ : rts RT) (usp buf cap plen d owned : Z) (payload : list byte)
    (ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6 : word) (c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (T : TSet) (c : config),
  TCTX RT OUT_rep ERR_rep LIB XENV Σ so usp buf cap plen d owned payload c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m ->
  1 <= k <= 4 -> k * FUZZ_COST <= rt_credit RT Σ -> Z.of_nat (length (rt_live RT Σ)) + FUZZ_LEAK * k <= 10 ->
  pl = map bv_unsigned payload -> atx2 m ->
  ASTA RT Σ (PMfd fds0 fs)
    (eq (MS (mkR ra (Z_to_bv 64 (usp - 160)) gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                 (Z_to_bv 64 owned) s3 (Z_to_bv 64 TR_LATCH) (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 W_M2) s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 TR_LOOP) fc None m (seg_rom asegs))) c ->
  (forall c', TLOOP RT OUT_rep ERR_rep XENV XENV_FP LIB fs pl k so usp buf cap x0 x1 x2 x3 x4 x5 x6 x7 c' -> realizes asegs c' T) ->
  realizes asegs c T.
Proof using AF OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR.
  intros pl k so Σ usp buf cap plen d owned payload ra gp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s8 s9 s10 s11 t3 t4 t5 t6
    c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 F fc m T c HT Hk HCR HLK HM HAT HA Hkont.
  pose proof HT as (ART0 & MI0 & CLX0 & FR0 & TF0 & ST0 & B16 & ULO & USP0 & SPW & LV & FRS & PL & PB & BD & P0 & P1 & CAP0 & UT0 & VS0).
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof XTR as (_ & XINCB & _ & INFP).
  pose proof (XINCB m (proj1 (proj2 (proj2 CLX0)))) as IC0.
  pose proof (tr_loop_top (usp - 160) ra gp (Z_to_bv 64 TP_A) t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 d) a0 a1 a2 a3 a4 a5 a6 a7
                (Z_to_bv 64 owned) s3 (Z_to_bv 64 k) s8 s9 s10 s11 t3 t4 t5 t6 (Z_to_bv 8 0) F fc m IC0 MI0) as W.
  lazymatch type of W with evt asegs _ ?X =>
    assert (W' : forall ms, eq X ms -> evt asegs _ ms) by (intros ms <-; exact W) end.
  clear W.
  apply (cps_realizes asegs _ _ _ c (asta_evt RT AF Σ _ fs _ _ W') HA).
  intros cf1 Hc1. apply Hkont.
  destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & IC1) & Hc1').
  pose proof (proj1 (XENV_img IN_CB INFP)) as CSI. pose proof (client_static_range _ CSI) as RGI.
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (usp - 160) ART0); [ul| |exact WM1].
    intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. intros Hin. apply Ha. right; left.
    replace (bv_unsigned a) with IN_CB by lia. exact CSI. }
  assert (AGX : agree_ximg m m1) by (apply (agree_ximg_of_munch _ _ _ MU1); intros x Hx Hn; cbn [outside]; split; [lia| exact I]).
  assert (CLX1 : CLX OUT_rep ERR_rep (XSUSP XENV XENV_FP) LIB so m1)
    by exact (CLX_susp OUT_rep ERR_rep IO_FP XENV XENV_FP LIB OUT_loc ERR_loc LIB_loc IO_img XENV_img XTR so m m1 _ CLX0 AGX WM1 IC1).
  assert (AGS : agree_on (fun x => usp - 160 <= x < USTACK_TOP) m m1).
  { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [ul| exact I]. }
  assert (AGD : agree_on (fun x => d <= x < d + plen) m m1).
  { destruct (Z.eq_dec plen 0) as [Z0|NZ]; [intros a Ha; lia|].
    assert (IN : In (owned, plen) (rt_live RT Σ)) by (eapply TCTX_in_owned; [exact HT| exact NZ]).
    pose proof (af_live_range RT AF Σ m owned plen ART0 IN) as (R1 & R2 & R3). rewrite (P1 ltac:(lia)) in *.
    apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  assert (ST1 : stk asegs m1 (rt_sp0 RT Σ - ASTK) (usp - 160)).
  { apply (stk_agree asegs m m1 _ _ ST0); [| exact WM1]. apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn. split; [| exact I]. ul. }
  exists Σ, plen, d, owned, payload, gp, t0, t1, t2, a2, a3, a4, a5, a6, a7, s3, s8, s9, s10, s11.
  exists t3, t4, t5, t6, c0, c1, c2, c3, c4, c5, c6, c7, F, fc, m1.
  split; [exact Hc1'|].
  assert (AT1 : atx2 m1).
  { apply (atx2_agree m m1 HAT). apply (agree_of_munch _ _ _ _ MU1). intros x (lo & hi & Hin & Hx). cbn [outside]. split; [| exact I].
    unfold ATX_FP in Hin. unfold IN_CB. cbn in Hin. destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia. }
  split; [| split; [exact Hk| split; [exact HCR| split; [exact HLK| split; [exact HM| split; [exact IC1| exact AT1]]]]]].
  exact (TCTX_agree RT OUT_rep ERR_rep LIB AF XENV (XSUSP XENV XENV_FP) Σ Σ so so usp buf cap plen d owned payload
           c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 x2 x3 x4 x5 x6 x7 m m1 HT ART1 MI1 WM1 ST1 eq_refl eq_refl eq_refl FRS CLX1 AGS AGD).
Qed.

End TrLoop.
