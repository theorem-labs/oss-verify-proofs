(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzSkW4U GzSkW8U.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.



Lemma seek_back_to_call : forall (ra gp tp t0 t1 t2 s0 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos : Z) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_mode g = GZ_READ -> gz_rd g = true -> -2^31 <= gz_how g < 2^31 -> gz_how g <> COPY ->
  -2^63 <= pos <= GzSeekM.GZ_OFF_MAX -> -2^63 <= gz_pos g < 2^63 -> pos < gz_pos g ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall (a1' a2' a3' a4' : word),
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 396)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                (Z_to_bv 64 pos) (Z_to_bv 64 p) a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 pos) (Z_to_bv 64 p)
                        (Z_to_bv 64 (gz_pos g)) a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 248)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hm Hrd Hhr Hhc Hpos Hxp Hlt Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
  replace (pick (gz_rd g) (gz_how g) hw) with (gz_how g) in Hc by (unfold pick; rewrite Hrd; reflexivity).
  rewrite Hm. unfold GZ_READ. unfold COPY in Hhc.
   
  zstep. zstep. zstep. brc.
   
  zstep. rewrite (sx32_small (gz_how g)) by (clear - Hhr; lia). zstep. zstep. br_ne_t K1.
   
  zstep.
  rewrite GzSkW4U.bv_lts_s64, (GzSeekM.s64_id pos), (GzSeekM.s64_id (gz_pos g))
    by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
  rewrite (proj2 (Z.ltb_lt pos (gz_pos g)) Hlt). brc.
  zstep. zstep.
  apply evt_done. apply HP.
Qed.

 
Lemma seek_back_fail_after : forall (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsUS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 (-1)) a1 a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 396)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI HP.
  zstep. zstep. brc.
  zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep. zstep.
  apply evt_done. apply HP. exact ST.
Qed.

 
Lemma cells_nx_mod : forall (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte),
  gz_next_live g = false ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa (nx mod 18446744073709551616) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 NL Hc.
  replace (gz_cells g pa ma ia oa (nx mod 18446744073709551616) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
    with (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2); [exact Hc |].
  unfold gz_cells, c8. rewrite NL. rewrite (Z_to_bv_mod64 nx). reflexivity.
Qed.



Lemma seek_back_ok_after : forall (ra gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g1 : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_mode g1 = GZ_READ -> gz_have g1 = 0 -> gz_pos g1 = 0 ->
  0 <= pos <= GzSeekM.GZ_OFF_MAX ->
  rw_cells psegsUS m p (gz_cells g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  p + 248 <= bv_unsigned spe + -32 \/ bv_unsigned spe <= p -> mem_inv psegsUS m ->
  (forall (m' : mem) (a1' a2' a3' a4' a5' a6' : word) (nx' : Z),
     munch [(p, p + 152); (p + 160, p + 176)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned spe) ->
     rw_cells psegsUS m' p (gz_cells (snd (GzSeekM.gz_seek_tail g1 pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao
                             pad1 pad2 zr1 zr2) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 pos)
                        (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 396)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hm Hh0 Hx0 Hpos Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI PSP MI HP.
  assert (Hrd : gz_rd g1 = true) by (unfold gz_rd; rewrite Hm; apply Z.eqb_refl).
  assert (NL : gz_next_live g1 = false) by (unfold gz_next_live; rewrite Hrd, Hh0; reflexivity).
  pose proof (cells_nx_mod m p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 NL Hc) as Hc0.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. zstep. brc.
   
  zstep. zstep.
  apply (GzSkW8U.seek_read_skip_machine ra gp tp t0 t1 t2 (Z_to_bv 64 p) _ _ a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m p g1 pa ma ia oa (nx mod 18446744073709551616) st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
           pos lo spe j s1o s0o rao P).
  all: try assumption.
  - unfold GzSeekM.GZ_OFF_MAX in *. lia.
  - rewrite Hx0. lia.
  - rewrite Hx0. unfold GzSeekM.GZ_OFF_MAX in *. lia.
  - rewrite Hh0. lia.
  - rewrite Hh0. lia.
  - rewrite NL. apply Z.mod_pos_bound. lia.
  - rewrite Hx0, Hh0. lia.
Qed.
