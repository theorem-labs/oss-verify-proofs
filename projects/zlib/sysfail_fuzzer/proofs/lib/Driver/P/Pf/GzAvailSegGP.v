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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzAvailSegP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

Definition PC_GAV_LOOP : Z := (addr! (AddrPS.f_gz_avail + 0xbc)).

Definition PC_GAV_COPY : Z := (addr! (AddrPS.f_gz_avail + 0x70)).
Definition PC_GAV_COPIED : Z := (addr! (AddrPS.f_gz_avail + 0x8c)).



Definition PC_GAV_ERR : Z := (addr! (AddrPS.f_gz_avail + 0x138)).
Definition PC_GAV_STRERR_RET : Z := (addr! (AddrPS.f_gz_avail + 0x158)).
Definition PC_GAV_GZERR_RET : Z := (addr! (AddrPS.f_gz_avail + 0x168)).

 
Ltac gav_sb U IDX :=
  let SOK := fresh "SOK" in
  lazymatch type of U with u8arr _ ?mm ?Aa ?bs =>
    pose proof (u8arr_store_ok psegsS mm Aa bs IDX _ U ltac:(lia) eq_refl) as SOK end;
  step;
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm ?a (le1 ?v)) _) =>
    lazymatch type of U with u8arr _ _ ?Aa ?bs =>
      replace (write_to_mem mm a (le1 v)) with (write_to_mem mm (wa (Aa + IDX)) [Z_to_bv 8 (bv_unsigned v)])
        by (f_equal; try reflexivity; unfold wa; f_equal; lia);
      let U' := fresh "U" in
      pose proof (u8arr_write psegsS mm Aa bs IDX (Z_to_bv 8 (bv_unsigned v)) U ltac:(lia)) as U'
    end
  end;
  clear U; store_done; try clear SOK.

Lemma gav_byte : forall b : byte, Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (bv_unsigned b))) = b.
Proof.
  intros b. pose proof (bv_unsigned_in_range _ b) as R. unfold bv_modulus in R. cbn in R.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with (2 ^ 8). apply Z.mod_small. lia.
Qed.

Section AvailG.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte) (ni ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                       strategy reset skip seek err msg pad0 pad1).
 
Local Notation head0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level
                                        strategy reset skip seek err msg (pad0_ag 0 pad0) pad1).
Local Notation headv v err := (gz_head have nxt pos mode fd path size want inp outp direct how start 0 past level
                                      strategy reset skip seek err msg (pad0_ag v pad0) pad1).
Local Notation zpub ni ain := (zs_head ni ain ti no ao to zp1 zp2).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.

 
Local Notation frm s4 s3 s2 s1 s0 ra := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
Lemma gavg_loop_read : forall (err n got len : Z) (E : word)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegsS m A (head0 0 err) ->
  0 <= got <= len -> len < 2 ^ 31 -> 0 <= n -> - 2 ^ 31 <= fd < 2 ^ 31 -> 0 <= inp -> inp + n + len < 2 ^ 63 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GAV_READ_RET) sp gp tp t0' t1' t2' (wz A) E (wz fd) (wz (inp + n + got))
                             (wz (Z.min (len - got) 0x40000000)) a3' a4' a5' a6' a7' (wz got) (wz (inp + n)) (wz len)
                             s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom psegsS))
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) E a0 a1 a2 a3 a4 a5 a6 a7 (wz got) (wz (inp + n)) (wz len)
             s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_LOOP) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH HG HL HN HFD HIN HB MI.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold PC_GAV_LOOP.
  do 3 zs.
  destruct (Z_lt_dec (len - got) 0x40000000) as [LT|GE].
  - br_true. do 5 zs. rewrite Z.min_l by lia. rewrite (Z.mod_small got 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 6 zs. rewrite Z.min_r by lia. rewrite (Z.mod_small got 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

 
Lemma gavg_more : forall (n got len r : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  0 <= got -> 0 < r -> got + r < len -> len < 2 ^ 31 -> 0 <= inp -> inp + n + len < 2 ^ 63 -> 0 <= n ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GAV_READ_RET) sp gp tp t0' t1' t2' (wz A) E a0' a1' a2' a3' a4' a5' a6' a7'
                             (wz (got + r)) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                        F (wz PC_GAV_LOOP) fc None m (seg_rom psegsS))
    (MS (mkR (wz PC_GAV_READ_RET) sp gp tp t0 t1 t2 (wz A) E (wz r) a1 a2 a3 a4 a5 a6 a7 (wz got) (wz (inp + n))
             (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros HG HR HGL HL HIN HB HN MI.
  unfold PC_GAV_READ_RET. do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_true.
  apply evt_done. do 15 eexists. reflexivity.
Qed.



Lemma gavg_done : forall (err n got len r : Z) (E : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra) ->
  stk psegsS m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head0 0 err) -> rw_cells psegsS m (A + 136) (zpub ni n) ->
  0 <= got -> 0 <= r -> got + r <= len -> (r = 0 \/ len <= got + r) -> 0 <= n -> n + len < 2 ^ 31 ->
  0 <= inp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegsS)
               /\ munch [(A + 88, A + 92); (A + 136, A + 148)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
               /\ stk psegsS m' lo (bv_unsigned sp)
               /\ rw_cells psegsS m' A (head0 (if r =? 0 then 1 else 0) err)
               /\ rw_cells psegsS m' (A + 136) (zpub inp (n + got + r)))
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) E (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz got) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HG HR HGL HEND HN HNL HIN MI.
  pose proof (munch_refl [(A + 88, A + 92); (A + 136, A + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GAV_READ_RET.
  destruct (Z.eq_dec r 0) as [R0|RP].
  - subst r. rewrite Z.add_0_r. cbn [Z.eqb].
    do 2 zs. br_true. zs. br_false.
    do 8 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [unfold gz_head; exact GH| unfold zs_head; exact ZP].
  - replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact RP).
    do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_false. zs.
    do 6 zs.
    do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    split; [unfold gz_head; exact GH| unfold zs_head; rewrite Z.add_assoc in ZP; exact ZP].
Qed.



Lemma gavg_entry0 : forall (err : Z) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 err) -> rw_cells psegsS m (A + 136) (zpub ni 0) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= inp < 2^63 ->
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned tp + -164))
                             a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz inp) (wz size) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GAV_LOOP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra)
               /\ stk psegsS m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegsS m' A (head0 0 err) /\ rw_cells psegsS m' (A + 136) (zpub ni 0)
               /\ rw_cells psegsS m' (bv_unsigned tp + -164) [C4 (wz 0)]
               /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136);
                         (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
               /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HIN ER TP1 TP2 TP3 MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136);
                          (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  - do 5 zs. do 5 zs. br_true. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 5 zs. do 5 zs. br_false. do 2 zs. br_false. do 2 zs. br_true. do 2 zs. br_true.
    do 6 zs. zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r.
    apply evt_done. do 17 eexists. split; [reflexivity|].
    split; [exact FR|]. split; [exact STK|]. split; [apply head_again_set; [exact L12| exact GH]|].
    split; [unfold zs_head; exact ZP|]. split; [eassumption|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.



Lemma gavg_copy_loop : forall (k : nat) (i n off : Z) (data S D : list byte) (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  Z.of_nat k + i = n -> (0 < k)%nat -> 0 <= i -> 0 <= off ->
  length D = length data -> off + n <= Z.of_nat (length data) ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  (forall j, 0 <= j < i -> nth_error D (Z.to_nat j) = nth_error S (Z.to_nat j)) ->
  (forall j, i <= j -> nth_error D (Z.to_nat j) = nth_error data (Z.to_nat j)) ->
  u8arr psegsS m inp D -> 0 < inp -> inp + Z.of_nat (length data) < 2 ^ 63 ->
  (inp + Z.of_nat (length data) <= A \/ A + 184 <= inp) ->
  rw_cells psegsS m A (head eof err) -> rw_cells psegsS m (A + 136) (zpub ni n) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a3' a4' m' D',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (inp + off + n)) (wz (inp + n)) (wz (inp + off + n))
                             a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GAV_COPIED) fc None m' (seg_rom psegsS)
               /\ u8arr psegsS m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ rw_cells psegsS m' A (head eof err) /\ rw_cells psegsS m' (A + 136) (zpub ni n)
               /\ munch [(inp, inp + Z.of_nat (length data))] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (inp + off + n)) (wz (inp + i)) (wz (inp + off + i))
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_COPY) fc None m (seg_rom psegsS)).
Proof.
  induction k as [|k IH]; intros i n off data S D eof err ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 t3 t4 t5 t6 F fc m Hk Hk0 Hi Hoff HL Hn HS HD1 HD2 U HI0 HI63 HDJ GH ZP MI; [lia|].
  pose proof (munch_refl [(inp, inp + Z.of_nat (length data))] m) as MU. pose proof (wmono_refl psegsS m) as WM.
   
  assert (Hb : exists b, nth_error D (Z.to_nat (off + i)) = Some b /\ nth_error S (Z.to_nat i) = Some b).
  { rewrite (HD2 (off + i)) by lia. rewrite (HS i) by lia.
    destruct (nth_error S (Z.to_nat i)) as [b|] eqn:E; [exists b; split; reflexivity|].
    exfalso. rewrite <- (HS i) in E by lia. apply nth_error_None in E. lia. }
  destruct Hb as (b & Eb & ESb).
  pose proof (u8arr_read psegsS m inp D (off + i) b (wa (inp + off + i)) U Eb ltac:(lia)
                ltac:(unfold wa; f_equal; lia)) as RD.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo. unfold PC_GAV_COPY.
  do 3 zs.
  gav_sb U i. rewrite gav_byte in U0.
  do 2 zs.
  assert (Hil : (Z.to_nat i < length D)%nat) by lia.
  assert (N1 : forall j, 0 <= j < i + 1 -> nth_error (upd D (Z.to_nat i) b) (Z.to_nat j) = nth_error S (Z.to_nat j)).
  { intros j Hj. destruct (Z.eq_dec j i) as [->|Ne].
    - rewrite nth_error_upd_same by exact Hil. symmetry. exact ESb.
    - rewrite nth_error_upd_other by lia. apply HD1. lia. }
  assert (N2 : forall j, i + 1 <= j -> nth_error (upd D (Z.to_nat i) b) (Z.to_nat j) = nth_error data (Z.to_nat j)).
  { intros j Hj. rewrite nth_error_upd_other by lia. apply HD2. lia. }
  assert (L1 : length (upd D (Z.to_nat i) b) = length data) by (rewrite upd_length; exact HL).
  destruct k as [|k].
  - zs. br_false.
    replace (inp + i + 1) with (inp + n) by lia. replace (inp + off + i + 1) with (inp + off + n) by lia.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact U0|]. split; [exact L1|].
    split; [intros j Hj; apply N1; lia|]. split; [intros j Hj; apply N2; lia|].
    split; [unfold gz_head; exact GH|]. split; [unfold zs_head; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. br_true.
    replace (inp + i + 1) with (inp + (i + 1)) by lia. replace (inp + off + i + 1) with (inp + off + (i + 1)) by lia.
    eapply evt_mono.
    { eapply (IH (i + 1) n off data S (upd D (Z.to_nat i) b) eof err); try eassumption; try lia;
        try (unfold gz_head; exact GH); try (unfold zs_head; exact ZP). }
    intros ms' (a3' & a4' & m' & D' & E & U' & L' & N1' & N2' & G' & Z' & MU' & WM' & MI').
    exists a3', a4', m', D'. split; [exact E|]. split; [exact U'|]. split; [exact L'|].
    split; [exact N1'|]. split; [exact N2'|]. split; [exact G'|]. split; [exact Z'|].
    split; [exact (munch_trans _ _ _ _ MU MU')|]. split; [exact (wmono_trans _ _ _ _ WM WM')| exact MI'].
Qed.

 
Lemma gavg_copy_loop_eq : forall (k : nat) (i n off : Z) (data S D : list byte) (eof err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 r0 r1 r2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  r0 = wz (inp + off + n) -> r1 = wz (inp + i) -> r2 = wz (inp + off + i) ->
  Z.of_nat k + i = n -> (0 < k)%nat -> 0 <= i -> 0 <= off ->
  length D = length data -> off + n <= Z.of_nat (length data) ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  (forall j, 0 <= j < i -> nth_error D (Z.to_nat j) = nth_error S (Z.to_nat j)) ->
  (forall j, i <= j -> nth_error D (Z.to_nat j) = nth_error data (Z.to_nat j)) ->
  u8arr psegsS m inp D -> 0 < inp -> inp + Z.of_nat (length data) < 2 ^ 63 ->
  (inp + Z.of_nat (length data) <= A \/ A + 184 <= inp) ->
  rw_cells psegsS m A (head eof err) -> rw_cells psegsS m (A + 136) (zpub ni n) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a3' a4' m' D',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (inp + off + n)) (wz (inp + n)) (wz (inp + off + n))
                             a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GAV_COPIED) fc None m' (seg_rom psegsS)
               /\ u8arr psegsS m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ rw_cells psegsS m' A (head eof err) /\ rw_cells psegsS m' (A + 136) (zpub ni n)
               /\ munch [(inp, inp + Z.of_nat (length data))] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 r0 r1 r2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_COPY) fc None m (seg_rom psegsS)).
Proof. intros until m. intros -> -> ->. apply gavg_copy_loop. Qed.



Lemma gavg_entry_n : forall (err n off : Z) (data S : list byte) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 err) -> rw_cells psegsS m (A + 136) (zpub ni n) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 < n -> ni = inp + off -> 0 <= off -> off + n <= size ->
  u8arr psegsS m inp data -> Z.of_nat (length data) = size ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  0 < inp -> inp + size <= lo -> (inp + size <= A \/ A + 184 <= inp) ->
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  (bv_unsigned tp + -160 <= inp \/ inp + size <= bv_unsigned tp + -164) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' D',
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned tp + -164))
                             a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz (inp + n)) (wz (size - n)) s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (wz PC_GAV_LOOP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra)
               /\ stk psegsS m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegsS m' A (head0 0 err) /\ rw_cells psegsS m' (A + 136) (zpub ni n)
               /\ rw_cells psegsS m' (bv_unsigned tp + -164) [C4 (wz 0)]
               /\ u8arr psegsS m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (inp, inp + size);
                         (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
               /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HN Eni Hoff Hon U HL HSD HI0 HIlo HDJ ER TP1 TP2 TP3 TP4 MI.
  assert (L12 : (12 <= length pad0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136);
                          (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. unfold Z_OK, Z_BUF_ERROR in HE.
  unfold GZ_AVAIL. carve_frame 48%nat STK.
  destruct HE as [HE|HE]; subst err.
  1: (do 5 zs).
  1: (do 5 zs; br_true; do 2 zs; br_true).
  2: (do 5 zs).
  2: (do 5 zs; br_false; do 2 zs; br_false; do 2 zs; br_true).
  1: (do 2 zs; br_false; do 3 zs).
  2: (do 2 zs; br_false; do 3 zs).
  all: destruct (Z.eq_dec off 0) as [O0|OP].
   
  3: (br_true; do 6 zs).
  3: (zs; zs; do 3 zs; zs; zs; zs;
         rewrite ?(Z.mod_small n 4294967296) by lia;
         apply evt_done; do 17 eexists; exists data; split; [reflexivity|];
         split; [exact FR|]; split; [exact STK|];
         split; [apply head_again_set; [exact L12| exact GH]|];
         split; [unfold zs_head; exact ZP|]; split; [eassumption|];
         split; [first [eassumption
                       | destruct U as [Ub Uw]; split;
                         [eapply bytes_at_transport; [exact Ub| exact MU| cbn; repeat split; lia]
                         | eapply wr_at_transport; [exact Uw| exact WM]]]|];
         split; [reflexivity|];
         split; [intros j Hj; rewrite <- (HSD j Hj); subst off; reflexivity|];
         split; [intros j _; reflexivity|];
         split; [eapply munch_weaken; [| exact MU]; intros x Hx; clear - Hx; cbn in Hx |- *; tauto|];
         split; [exact WM| eassumption]).
  1: (br_true; do 6 zs).
  1: (zs; zs; do 3 zs; zs; zs; zs;
         rewrite ?(Z.mod_small n 4294967296) by lia;
         apply evt_done; do 17 eexists; exists data; split; [reflexivity|];
         split; [exact FR|]; split; [exact STK|];
         split; [apply head_again_set; [exact L12| exact GH]|];
         split; [unfold zs_head; exact ZP|]; split; [eassumption|];
         split; [first [eassumption
                       | destruct U as [Ub Uw]; split;
                         [eapply bytes_at_transport; [exact Ub| exact MU| cbn; repeat split; lia]
                         | eapply wr_at_transport; [exact Uw| exact WM]]]|];
         split; [reflexivity|];
         split; [intros j Hj; rewrite <- (HSD j Hj); subst off; reflexivity|];
         split; [intros j _; reflexivity|];
         split; [eapply munch_weaken; [| exact MU]; intros x Hx; clear - Hx; cbn in Hx |- *; tauto|];
         split; [exact WM| eassumption]).
   
  all: br_false; do 5 zs.
  all: rewrite (Z.mod_small (n + -1) 4294967296) by lia.
  all: eapply evt_cut;
         [eapply (gavg_copy_loop_eq (Z.to_nat n) 0 n off data S data 0 _);
            try (f_equal; lia); try lia; try eassumption;
            try (intros j Hj; reflexivity); try (unfold gz_head; eassumption); try (unfold zs_head; eassumption)|].
  all: intros ms' (a3' & a4' & m' & D' & E & U' & L' & N1 & N2 & G' & Z' & MU' & WM' & MI'); subst ms'.
  all: unfold gz_head in G'; unfold zs_head in Z'.
  all: eapply rw_cells_transport in FR; [| exact MU' | exact WM' | cbn; repeat split; lia].
  all: eapply stk_transport_disjoint in STK; [| exact MU' | exact WM' | cbn; repeat split; lia].
  all: eapply rw_cells_transport in ER; [| exact MU' | exact WM' | cbn; repeat split; lia].
  

  1: assert (MUc : munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (inp, inp + size);
                            (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m')
         by (eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU']];
             intros x Hx; clear - Hx HL; cbn in Hx |- *; rewrite ?HL; tauto).
  2: assert (MUc : munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (inp, inp + size);
                            (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m')
         by (eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU']];
             intros x Hx; clear - Hx HL; cbn in Hx |- *; rewrite ?HL; tauto).
  all: pose proof (wmono_trans _ _ _ _ WM WM') as WMc.
  all: clear MU MU' WM WM'.
  all: pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136);
                               (bv_unsigned tp + -164, bv_unsigned tp + -160)] m') as MU2.
  all: pose proof (wmono_refl psegsS m') as WM2.
  1: (zs; do 6 zs).
  1: (zs; zs; do 3 zs; zs; zs; zs).
  2: (zs; do 6 zs).
  2: (zs; zs; do 3 zs; zs; zs; zs).
  all: rewrite ?(Z.mod_small n 4294967296) by lia.
  all: apply evt_done; do 17 eexists; exists D'; split; [reflexivity|].
  all: split; [exact FR|]; split; [exact STK|]; split; [apply head_again_set; [exact L12| exact G']|];
       split; [unfold zs_head; exact Z'|]; split; [eassumption|].
  all: split; [first [eassumption
                     | destruct U' as [Ub Uw]; split;
                       [eapply bytes_at_transport; [exact Ub| exact MU2| cbn; repeat split; lia]
                       | eapply wr_at_transport; [exact Uw| exact WM2]]]|].
  all: split; [exact L'|]; split; [exact N1|]; split; [exact N2|].
  all: split; [exact MUc|].
  all: split; [exact WMc| eassumption].
Qed.

 
Lemma gavg_entry : forall (err n off : Z) (data S : list byte) (ev : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 err) -> rw_cells psegsS m (A + 136) (zpub ni n) ->
  (err = Z_OK \/ err = Z_BUF_ERROR) -> 0 < size < 2^30 -> 0 <= n ->
  (0 < n -> ni = inp + off /\ 0 <= off /\ off + n <= size) ->
  u8arr psegsS m inp data -> Z.of_nat (length data) = size ->
  (forall j, 0 <= j < n -> nth_error data (Z.to_nat (off + j)) = nth_error S (Z.to_nat j)) ->
  0 < inp -> inp + size <= lo -> (inp + size <= A \/ A + 184 <= inp) ->
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  (bv_unsigned tp + -160 <= inp \/ inp + size <= bv_unsigned tp + -164) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' D',
               ms' = MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz (bv_unsigned tp + -164))
                             a0 a1 a2 a3 a4 a5 a6 a7 (wz 0) (wz (inp + n)) (wz (size - n)) s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (wz PC_GAV_LOOP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra)
               /\ stk psegsS m' lo (bv_unsigned sp + -48)
               /\ rw_cells psegsS m' A (head0 0 err) /\ rw_cells psegsS m' (A + 136) (zpub ni n)
               /\ rw_cells psegsS m' (bv_unsigned tp + -164) [C4 (wz 0)]
               /\ u8arr psegsS m' inp D' /\ length D' = length data
               /\ (forall j, 0 <= j < n -> nth_error D' (Z.to_nat j) = nth_error S (Z.to_nat j))
               /\ (forall j, n <= j -> nth_error D' (Z.to_nat j) = nth_error data (Z.to_nat j))
               /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (A, A + 136); (inp, inp + size);
                         (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
               /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH ZP HE HS HN HOFF U HL HSD HI0 HIlo HDJ ER TP1 TP2 TP3 TP4 MI.
  destruct (Z.eq_dec n 0) as [N0|NP].
  - subst n. rewrite Z.add_0_r, Z.sub_0_r.
    eapply evt_mono.
    { eapply gavg_entry0; [exact STK| exact LO1| exact SP63| exact GH| exact ZP| exact HE| exact HS| lia| exact ER|
                           exact TP1| exact TP2| exact TP3| exact MI]. }
    intros ms' (r0 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                -> & FR & STK' & GH' & ZP' & ER' & MU & WM & MI').
    exists r0, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m', data.
    split; [reflexivity|]. split; [exact FR|]. split; [exact STK'|]. split; [exact GH'|]. split; [exact ZP'|].
    split; [exact ER'|].
    split.
    { destruct U as [Ub Uw]. split.
      - eapply bytes_at_transport; [exact Ub| exact MU|]. cbn. repeat split; lia.
      - eapply wr_at_transport; [exact Uw| exact WM]. }
    split; [reflexivity|]. split; [intros j0 Hj0; lia|]. split; [intros j0 _; reflexivity|].
    split; [eapply munch_weaken; [| exact MU]; intros x Hx; clear - Hx; cbn in Hx |- *; tauto|].
    split; [exact WM| exact MI'].
  - destruct (HOFF ltac:(lia)) as (Eni & Hoff & Hon).
    eapply gavg_entry_n; first [eassumption | lia].
Qed.

 
 
 
 



Lemma gavg_err : forall (err n got len e P : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells psegsS m A (head0 0 err) -> (12 <= length pad0)%nat ->
  rw_cells psegsS m P [C4 (wz e)] -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < e < 4096 -> (e <> 11 \/ got = 0) -> 0 <= got < 2 ^ 31 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GAV_STRERR_RET) sp gp tp t0 t1 t2 (wz A) (wz P) (wz e) a1' a2 a3 a4 a5 a6 a7
                             (wz got) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GAV_STRERROR) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (headv (if e =? 11 then 1 else 0) err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR (wz PC_GAV_READ_RET) sp gp tp t0 t1 t2 (wz A) (wz P) (wz (-1)) a1 a2 a3 a4 a5 a6 a7 (wz got)
             (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH L12 C HP He HEG HG MI.
  assert (L12' : (12 <= length (pad0_ag 0 pad0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HP.
  unfold PC_GAV_READ_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  destruct (Z.eq_dec e 11) as [E11|N11].
  - destruct HEG as [HEG|G0]; [exfalso; exact (HEG E11)|]. subst got.
    do 3 zs. br_false. do 2 zs. zs. br_false. zs. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_eq e 11) E11).
    split; [rewrite <- (pad0_ag_ag 1 0 pad0 L12); apply head_again_set; [exact L12'| exact GH]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - do 3 zs. br_true. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_neq e 11) N11).
    split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.



Lemma gavg_err_again_ret : forall (err n got len P : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra) ->
  stk psegsS m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head0 0 err) -> rw_cells psegsS m (A + 136) (zpub ni n) -> (12 <= length pad0)%nat ->
  rw_cells psegsS m P [C4 (wz 11)] -> P + 4 <= lo -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < got -> got <= len -> 0 <= n -> n + len < 2 ^ 31 -> 0 <= inp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom psegsS)
               /\ munch [(A + 76, A + 80); (A + 136, A + 148)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
               /\ stk psegsS m' lo (bv_unsigned sp)
               /\ rw_cells psegsS m' A (headv 1 err)
               /\ rw_cells psegsS m' (A + 136) (zpub inp (n + got)))
    (MS (mkR (wz PC_GAV_READ_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz A) (wz P) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz got) (wz (inp + n)) (wz len) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_READ_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP L12 C HP1 HP2 HG HGL HN HNL HIN MI.
  assert (L12' : (12 <= length (pad0_ag 0 pad0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A + 76, A + 80); (A + 136, A + 148)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, HP2.
  unfold PC_GAV_READ_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  do 3 zs. br_false. do 2 zs. zs. br_true.
  do 6 zs.
  do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [rewrite <- (pad0_ag_ag 1 0 pad0 L12); apply head_again_set; [exact L12'| exact GH]|].
  unfold zs_head; exact ZP.
Qed.

 
Lemma gavg_err_strerr : forall (M : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  mem_inv psegsS m ->
  evt psegsS (fun ms' => ms' = MS (mkR (wz PC_GAV_GZERR_RET) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) (wz M) a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GAV_GZERROR) fc None m (seg_rom psegsS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_STRERR_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros MI. unfold PC_GAV_STRERR_RET, PC_GAV_GZERR_RET, GAV_GZERROR.
  do 4 zs. apply evt_done. reflexivity.
Qed.

 
Lemma gavg_err_ret : forall
    (ra ra' sp gp tp t0 t1 t2 s0 s1 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s2' s3' s4' s5 s6 s7 s8 s9 s10 s11
     t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -48) (frm s4 s3 s2 s1 s0 ra) ->
  stk psegsS m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6)
                        F (ret_pc ra) fc None m (seg_rom psegsS)
               /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra' (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6)
        F (wz PC_GAV_GZERR_RET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. unfold PC_GAV_GZERR_RET.
  do 2 zs. do 7 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. do 14 eexists. split; [reflexivity| exact STK].
Qed.

End AvailG.
