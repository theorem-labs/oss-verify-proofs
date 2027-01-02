(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW4 GzSkW8.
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
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Definition zfr (j : list byte) (s3o s2o s1o s0o rao : word) : list cell := [CB 8 j; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao].

 
Lemma zero_epi : forall (ra gp tp t0 t1 t2 s0 s1 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (spe : word) (j : list byte) (s3o s2o s1o s0o rao : word)
    (P : machine_state -> Prop),
  rw_cells psegsS m (bv_unsigned spe + -48) (zfr j s3o s2o s1o s0o rao) ->
  stk psegsS m lo (bv_unsigned spe + -48) -> 0 <= lo -> lo + 48 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  (stk psegsS m lo (bv_unsigned spe) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o s1 a1 a2 a3 a4 a5 a6 a7 s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rao) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 300)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI HP. unfold zfr in FR.
  zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep. zstep.
  apply evt_done. apply HP. exact ST.
Qed.

 
Lemma zero_after_init : forall (ra gp tp t0 t1 t2 s0 s1 s2 s3 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (spe : word) (P : machine_state -> Prop),
  -2^63 <= r < 2^63 ->
  (r = -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1))
                        a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gz_zero + 300)) fc None m (seg_rom psegsS))) ->
  (r <> -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) (Z_to_bv 64 r)
                         a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrPS.f_gz_zero + 52)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 44)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hr HF HO.
  zstep. zstep.
  destruct (Z.eq_dec r (-1)) as [E|E].
  - subst r. brc. apply evt_done. apply HF. reflexivity.
  - br_eq_f K. apply evt_done. apply HO. exact E.
Qed.

 
Lemma zero_avail : forall (ra gp tp t0 t1 t2 s1 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 <= gz_avail_in g < 2^31 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (gz_avail_in g = 0 -> forall a0' : word,
     P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0' a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 80)) fc None m
           (seg_rom psegsS))) ->
  (gz_avail_in g <> 0 ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_zero + 72)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 52)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hav Hc L1 L2 L3 L4 HZ HN.
  unfold gz_cells, c4, c8 in Hc.
  zstep. rewrite (sx32_small (gz_avail_in g)) by (clear - Hav; lia). zstep.
  destruct (Z.eq_dec (gz_avail_in g) 0) as [E|E].
  - rewrite E. brc. apply evt_done. apply HZ. exact E.
  - br_eq_f K. zstep. zstep. zstep. apply evt_done. apply HN. exact E.
Qed.

 
Lemma zero_after_comp0 : forall (ra gp tp t0 t1 t2 s0 s1 s2 s3 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (r : Z) (spe : word) (P : machine_state -> Prop),
  -2^63 <= r < 2^63 ->
  (r = -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) (Z_to_bv 64 (-1))
                        a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (AddrPS.f_gz_zero + 300)) fc None m (seg_rom psegsS))) ->
  (r <> -1 -> P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (-1)) (Z_to_bv 64 r)
                         a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (AddrPS.f_gz_zero + 80)) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 72)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hr HF HO.
  zstep. zstep.
  destruct (Z.eq_dec r (-1)) as [E|E].
  - subst r. brc. apply evt_done. apply HF. reflexivity.
  - br_eq_f K. apply evt_done. apply HO. exact E.
Qed.

 
Lemma sllsrl32_small : forall e, 0 <= e < 2^32 -> Z.shiftr (Z.shiftl e 32 mod 18446744073709551616) 32 = e.
Proof.
  intros e He. change (2^32) with 4294967296 in He.
  rewrite (Z.shiftl_mul_pow2 e 32) by lia. change (2^32) with 4294967296.
  rewrite (Z.mod_small (e * 4294967296)) by lia.
  rewrite (Z.shiftr_div_pow2 (e * 4294967296) 32) by lia. change (2^32) with 4294967296.
  apply Z.div_mul. lia.
Qed.

 
Lemma zero_to_memset : forall (ra gp tp t0 t1 t2 s1 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < gz_size g < 2^31 -> 0 < gz_skip g < 2^63 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
   P (MS (mkR (Z_to_bv 64 (AddrPS.f_gz_zero + 116)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p)
              (Z_to_bv 64 n) (Z_to_bv 64 ia) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_memset) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gz_zero + 80)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hsz Hsk Hc L1 L2 L3 L4 HP.
  unfold gz_cells, c4, c8 in Hc.
   
  zstep. rewrite (GzSkW8.zx32_small (gz_size g)) by (clear - Hsz; lia). zstep. zstep.
  rewrite GzSkW4.bv_lts_s64, (GzSeekM.s64_id (gz_skip g)), (GzSeekM.s64_id (gz_size g)) by lia.
  cbv zeta in HP.
  destruct (Z.ltb_spec (gz_skip g) (gz_size g)) as [K|K].
  -  
    cbv iota. zstep. zstep. zstep. zstep. zstep.
    rewrite (sllsrl32_small (gz_skip g)) by (clear - K Hsk Hsz; lia).
    apply evt_done. exact HP.
  -  
    cbv iota. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (sllsrl32_small (gz_size g)) by (clear - Hsz; lia).
    apply evt_done. exact HP.
Qed.
