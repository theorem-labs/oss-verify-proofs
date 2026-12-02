(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW4 GzSkW8 GzZrW2.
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
 
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.
 
Local Ltac br_eq_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K | exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_neq in K; lia ]
  end.

 
Definition zupd (n : Z) (g : gzst) : gzst :=
  gz_set_skip (gz_skip g - (n - gz_avail_in g)) (gz_set_pos (SysState.s64 (gz_pos g + (n - gz_avail_in g))) g).

Lemma zupd_next_live : forall n g, gz_next_live (zupd n g) = gz_next_live g.
Proof. intros n g. destruct g; reflexivity. Qed.
Lemma zupd_rd : forall n g, gz_rd (zupd n g) = gz_rd g.
Proof. intros n g. destruct g; reflexivity. Qed.
Lemma zupd_has_def : forall n g, gz_has_def (zupd n g) = gz_has_def g.
Proof. intros n g. destruct g; reflexivity. Qed.
Lemma zupd_skip : forall n g, gz_skip (zupd n g) = gz_skip g - (n - gz_avail_in g).
Proof. intros n g. destruct g; reflexivity. Qed.

 
Lemma kz : forall x, 0 <= x < 2^31 ->
  Z.shiftr (Z.shiftl (bv_swrap 32 x mod 18446744073709551616) 32 mod 18446744073709551616) 32 = x.
Proof.
  intros x Hx. rewrite (swrap32_small x) by lia. rewrite (Z.mod_small x 18446744073709551616) by lia.
  apply GzZrW2.sllsrl32_small. lia.
Qed.

Local Ltac zcells1 Hc :=
  unfold gz_cells, c4, c8; rewrite zupd_next_live, zupd_rd, zupd_has_def; unfold zupd;
  cbn [gz_set_skip gz_set_pos gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_next_in gz_next_out];
  lazymatch goal with
  | |- context [Z_to_bv 64 (SysState.s64 ?e)] =>
      rewrite (GzSkW4.Z_to_bv_cong (SysState.s64 e) e) by apply GzSkW4.s64_mod64
  end;
  exact Hc.

 
Lemma zero_after_comp1 : forall (ra gp tp t0 t1 t2 s2 s3 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n r : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < n < 2^31 -> 0 <= gz_avail_in g <= n -> -2^63 <= gz_skip g < 2^63 ->
  -2^63 <= r < 2^63 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsS m ->
  (r = -1 -> forall (m' : mem) (a1' a2' a3' s2' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 r)
                a1' a2' a3' a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_zero + 288)) fc None m' (seg_rom psegsS))) ->
  (r <> -1 -> gz_skip (zupd n g) = 0 -> forall (m' : mem) (a1' a2' a3' s2' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 r)
                a1' a2' a3' a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_zero + 300)) fc None m' (seg_rom psegsS))) ->
  (r <> -1 -> gz_skip (zupd n g) <> 0 -> forall (m' : mem) (a1' a2' a3' : word),
     munch [(p + 16, p + 120)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (zupd n g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) (Z_to_bv 64 r)
                a1' a2' a3' a4 a5 a6 a7 (Z_to_bv 64 (gz_skip (zupd n g))) (Z_to_bv 64 (-1))
                s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrPS.f_gz_zero + 196)) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 n)
                        (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrPS.f_gz_zero + 140)) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hn Hav Hsk Hr Hc L1 L2 L3 L4 MI HF HD HL.
  pose proof (munch_refl [(p + 16, p + 120)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  pose proof (zupd_skip n g) as ZS.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_avail_in g)) by (clear - Hav Hn; lia).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (kz (n - gz_avail_in g)) in * by (clear - Hn Hav; lia).
  zstep.
  destruct (Z.eq_dec r (-1)) as [E|E].
  - subst r. brc. apply evt_done. eapply HF; [reflexivity | exact MU | exact WM | exact MI |]. zcells1 Hc.
  - br_eq_f K. zstep.
    destruct (Z.eq_dec (gz_skip g) (n - gz_avail_in g)) as [E2|E2].
    + br_eq_t K. zstep. zstep. apply evt_done.
      eapply HD; [exact E | rewrite ZS; clear - E2; lia | exact MU | exact WM | exact MI |]. zcells1 Hc.
    + br_eq_f K. zstep. apply evt_done.
      eapply HL; [exact E | rewrite ZS; clear - E2; lia | exact MU | exact WM | exact MI |]. zcells1 Hc.
Qed.

 
Lemma zero_fail : forall (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsS m ->
  (forall (m' : mem) (a0' : word),
     munch [(p + 136, p + 148)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g)) pa ma ia oa nx st0 jk hw ef rs fn
                             ia no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 300)) fc None m'
           (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 288)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hc L1 L2 L3 L4 MI HP.
  pose proof (munch_refl [(p + 136, p + 148)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def, gz_bufs in *.
  cbn [gz_set_next_in gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_next_in gz_next_out gz_strm Z.eqb].
  exact Hc.
Qed.
