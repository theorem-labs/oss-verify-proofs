(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Port Require Import RehostP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ZIface(Z_OK, Z_BUF_ERROR, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_STREAM_END).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

Definition GZ_AVAIL : Z := (addr! AddrPS.f_gz_avail).
Definition PC_GAV_READ_RET : Z := (addr! (AddrPS.f_gz_avail + 0xe0)).

Section Avail.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg pad0 pad1).
 
Local Notation head0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                        strategy reset skip seek err msg (pad0_ag 0 pad0) pad1).
Local Notation zpub := (zs_head ni 0 ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.

 
Definition gav_ret (hd : list cell) (r : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp)
    /\ rw_cells psegsS m' A hd.

Lemma gav_eof : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head eof err) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> eof <> 0 -> - 2^31 <= eof < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (gav_ret (head eof err) 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE HEOF HEOFr MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. do 5 zs. br_true. do 2 zs. br_false. do 2 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
  - do 5 zs. do 5 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.

Lemma gav_fatal : forall (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head eof err) ->
  err <> Z_OK -> err <> Z_BUF_ERROR -> - 2^31 <= err < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (gav_ret (head eof err) (-1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HE1 HE2 HEr MI.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold Z_OK, Z_BUF_ERROR in HE1, HE2.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  do 5 zs. do 5 zs. br_false. do 2 zs. br_true. do 2 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold gav_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold gz_head. exact GH.
Qed.



Definition gav_at_read (err : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned tp + -164))
                  (wz fd) (wz inp) (wz size) a3 a4 a5 a6 a7 (wz 0) (wz inp) (wz size) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GI_READ) fc None m' (seg_rom psegsS)
    /\ rw_cells psegsS m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegsS m' lo (bv_unsigned sp + -48)
    /\ rw_cells psegsS m' A (head0 0 err) /\ rw_cells psegsS m' (A + 136) zpub
    /\ rw_cells psegsS m' (bv_unsigned tp + -164) [C4 (wz 0)]
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
    /\ wmono psegsS m m' /\ mem_inv psegsS m'.

Lemma gav_to_read : forall (err : Z) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 err) -> rw_cells psegsS m (A + 136) zpub ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= fd < 2^31 -> 0 <= inp < 2^63 ->
   
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  mem_inv psegsS m ->
  evt psegsS (gav_at_read err ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HFD HIN ER TP1 TP2 TP3 MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. do 5 zs. br_true. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. do 3 zs. br_true.
    do 5 zs. rewrite !Z.sub_0_r.
    apply evt_done. unfold gav_at_read. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 5 zs. do 5 zs. br_false. do 2 zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. do 3 zs. br_true.
    do 5 zs. rewrite !Z.sub_0_r.
    apply evt_done. unfold gav_at_read. do 13 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma gav_after_read0 : forall (err : Z) (s1 s1c : word)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head0 0 err) -> rw_cells psegsS m (A + 136) zpub ->
  0 <= inp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegsS)
               /\ munch [(A, A + 184)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
               /\ stk psegsS m' lo (bv_unsigned sp)
               /\ rw_cells psegsS m' A (head0 1 err) /\ rw_cells psegsS m' (A + 136) (zs_head inp 0 ti no ao to zp1 zp2))
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) s1c (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz 0) (wz inp) (wz size) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HIN MI.
  pose proof (munch_refl [(A, A + 184)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GAV_READ_RET. do 2 zs. br_true. zs. br_false.
  do 8 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
Qed.

End Avail.
