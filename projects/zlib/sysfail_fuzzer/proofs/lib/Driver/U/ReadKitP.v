(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memcpy F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP WriteCaseP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition read_body (s : sysS) (e fd n : Z) (buf_null : bool) (en : Z) : Z * Z * list Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, [], s)
  | Some d =>
    if d_acc d =? O_WRONLY then (-1, EBADF, [], s)
    else if n >? SSIZE_MAX then (-1, EFAULT, [], s)
    else if rw_overflows (d_off d) n then (-1, EINVAL, [], s)
    else
      let m := if (0 <=? d_off d) && (d_off d <? s_size s) then s_size s - d_off d else 0 in
      let m := if m >? n then n else m in
      let m := if m >? MAX_RW_COUNT then MAX_RW_COUNT else m in
      if buf_null && negb (m =? 0) then (-1, EFAULT, [], s)
      else
        let cls := entry_class K_READ en in
        let fin (k : Z) :=
          (k, e, file_copy_out s (d_off d) k, set_slot s (fd - FD_BASE) (set_off d (d_off d + k))) in
        if cls =? 1 then fin (if m >=? 2 then short_count m (entry_arg K_READ en) else m)
        else if cls =? 2 then (0, e, [], s)
        else if cls =? 3 then (-1, EIO, [], s)
        else if cls =? 4 then (-1, EINTR, [], s)
        else if (cls =? 5) && nonblock d then (-1, EAGAIN, [], s)
        else fin m
  end.

Lemma sys_read_body : forall s e fd n bn,
  sys_read s e fd n bn = read_body (ticked s K_READ) e fd n bn (entry_of s K_READ).
Proof. intros. unfold sys_read. rewrite tick_split. reflexivity. Qed.

 
Definition read_m (s : sysS) (d : desc) (n : Z) : Z :=
  let m := if (0 <=? d_off d) && (d_off d <? s_size s) then s_size s - d_off d else 0 in
  let m := if m >? n then n else m in
  if m >? MAX_RW_COUNT then MAX_RW_COUNT else m.

 
Definition read_go (s : sysS) (e fd : Z) (bn : bool) (en : Z) (d : desc) (m : Z) : Z * Z * list Z * sysS :=
  if bn && negb (m =? 0) then (-1, EFAULT, [], s)
  else
    let cls := entry_class K_READ en in
    let fin (k : Z) :=
      (k, e, file_copy_out s (d_off d) k, set_slot s (fd - FD_BASE) (set_off d (d_off d + k))) in
    if cls =? 1 then fin (if m >=? 2 then short_count m (entry_arg K_READ en) else m)
    else if cls =? 2 then (0, e, [], s)
    else if cls =? 3 then (-1, EIO, [], s)
    else if cls =? 4 then (-1, EINTR, [], s)
    else if (cls =? 5) && nonblock d then (-1, EAGAIN, [], s)
    else fin m.

Lemma read_body_go : forall s e fd n bn en d,
  desc_of s fd = Some d -> d_acc d <> O_WRONLY -> n <= SSIZE_MAX -> rw_overflows (d_off d) n = false ->
  read_body s e fd n bn en = read_go s e fd bn en d (read_m s d n).
Proof.
  intros s e fd n bn en d DS DA HN OV. unfold read_body. rewrite DS.
  replace (d_acc d =? O_WRONLY) with false by (symmetry; apply Z.eqb_neq; exact DA).
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  rewrite OV. reflexivity.
Qed.

 
Lemma memset_ZnPS : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (D n : Z) (junk : list byte),
  0 <= D < 2^64 -> 0 <= n < 2^64 -> rw_cells psegsUS m D [CB (Z.to_nat n) junk] -> mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(D, D + n)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)).
Proof.
  intros until junk. intros D0 N0 DST MI K.
  eapply evt_cut.
  { eapply F_memset.memset_spec with (junk := junk);
      rewrite ?(unsigned_lit D), ?(unsigned_lit n) by lia; [exact DST | exact MI]. }
  cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
  subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n) in * by lia.
  change (bv_unsigned (Z_to_bv 64 0) mod 256) with 0 in DC.
  eapply K; eassumption.
Qed.

 
Definition read_rest_P (X : sysS -> Z -> Z -> bool -> Z -> Prop) : Prop :=
  forall ra sp gp tp t0 t1 t2 s0o s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd n en lo : Z)
    (junk : list byte),
  X s fd n (bv_unsigned buf =? 0) en ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0o; C8 ra] ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a2 = Z_to_bv 64 n -> (0 <= n < 2 ^ 64)%Z ->
  (bv_unsigned buf <> 0%Z -> rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat (read_dst_len n)) junk]) ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + read_dst_len n <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + read_dst_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  (164 <= bv_unsigned tp)%Z ->
  let '(r, e', bs, s') := read_body s (bv_unsigned errv) fd n (bv_unsigned buf =? 0) en in
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) (read_dst_len n) junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 (Z_to_bv 64 AddrUS.d_fabsent)
               a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x6c))) fc None m (seg_rom psegsUS)).

 
Definition ropen (s : sysS) (fd : Z) : Prop :=
  3 <= fd < 67 /\ d_used (fd_slot s (fd - 3)) <> 0 /\ d_acc (fd_slot s (fd - 3)) <> 1.

 
 
Definition sgn_mask (doff : Z) : Z :=
  Z.land (Z.b2z (Z.lxor (Z.land doff 18446744073709551615) 9223372036854775808 <? 9223372036854775808) + -1)
    18446744073709551615.
 
Definition mval_c (z doff : Z) : Z :=
  Z.land (Z.land (Z.b2z (z <? Z.land (z - Z.land doff 18446744073709551615) 18446744073709551615) + -1)
                 18446744073709551615)
         (Z.land (z - Z.land doff 18446744073709551615) 18446744073709551615).

Lemma land_pow63_small : forall y, 0 <= y < 2 ^ 63 -> Z.land y 9223372036854775808 = 0.
Proof.
  intros y Hy. change 9223372036854775808 with (2 ^ 63).
  rewrite <- (Z.mod_small y (2 ^ 63) Hy). rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc. change (Z.land (Z.ones 63) (2 ^ 63)) with 0. apply Z.land_0_r.
Qed.

Lemma lxor_add63 : forall y, 0 <= y < 2 ^ 63 -> Z.lxor y 9223372036854775808 = y + 9223372036854775808.
Proof. intros y Hy. symmetry. apply Z.add_nocarry_lxor. apply land_pow63_small. exact Hy. Qed.

Lemma lxor_sub63 : forall y, 0 <= y < 2 ^ 63 -> Z.lxor (y + 9223372036854775808) 9223372036854775808 = y.
Proof.
  intros y Hy. rewrite <- (lxor_add63 y Hy). rewrite Z.lxor_assoc, Z.lxor_nilpotent. apply Z.lxor_0_r.
Qed.

Lemma sgn_mask_pos : forall doff, 0 <= doff < 2 ^ 63 -> sgn_mask doff = 18446744073709551615.
Proof.
  intros doff H. unfold sgn_mask. rewrite (land_ones_id doff) by lia. rewrite (lxor_add63 doff H).
  replace (doff + 9223372036854775808 <? 9223372036854775808) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma sgn_mask_neg : forall doff, - 2 ^ 63 <= doff < 0 -> sgn_mask doff = 0.
Proof.
  intros doff H. unfold sgn_mask.
  replace (Z.land doff 18446744073709551615) with ((doff + 2 ^ 63) + 9223372036854775808).
  2: { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
       rewrite <- (Z.mod_add doff 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
  rewrite (lxor_sub63 (doff + 2 ^ 63)) by lia.
  replace (doff + 2 ^ 63 <? 9223372036854775808) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma land_ones_l : forall x, 0 <= x < 2 ^ 64 -> Z.land 18446744073709551615 x = x.
Proof. intros x Hx. rewrite Z.land_comm. apply land_ones_id. exact Hx. Qed.

Lemma mval_c_ok : forall z doff, 0 <= doff < 2 ^ 63 -> 0 <= z < 2 ^ 64 ->
  mval_c z doff = (if (0 <=? doff) && (doff <? z) then z - doff else 0).
Proof.
  intros z doff HD HZ. unfold mval_c. rewrite (land_ones_id doff) by lia.
  replace (0 <=? doff) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  destruct (Z.ltb_spec doff z) as [L | L].
  - rewrite (land_ones_id (z - doff)) by lia.
    replace (z <? z - doff) with false by (symmetry; apply Z.ltb_ge; lia).
    change (Z.land (Z.b2z false + -1) 18446744073709551615) with 18446744073709551615.
    apply land_ones_l. lia.
  - destruct (Z.eq_dec z doff) as [E | E].
    + subst z. rewrite Z.sub_diag. change (Z.land 0 18446744073709551615) with 0. rewrite Z.land_0_r. reflexivity.
    + replace (Z.land (z - doff) 18446744073709551615) with (z - doff + 2 ^ 64).
      2: { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
           rewrite <- (Z.mod_add (z - doff) 1 (2 ^ 64)) by lia. rewrite Z.mod_small by lia. lia. }
      replace (z <? z - doff + 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
Qed.

 
Lemma read_tail : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd k lo L : Z)
    (junk : list byte) (bs : list Z) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> - 2 ^ 63 <= d_off d -> 0 <= k -> d_off d + k < 2 ^ 63 ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (bv_unsigned buf <> 0 ->
     rw_cells psegsUS m (bv_unsigned buf) [CB (length bs) (map (Z_to_bv 8) bs); CB (Z.to_nat L - length bs) (skipn (length bs) junk)]) ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0%Z ->
     (bv_unsigned buf + L <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  Z.of_nat (length bs) <= L ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) bs (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x244))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HP0 HK0 HPK SC ERR ST LO FR MI BUF SEP1 SEP2 SEP3 SEPB LB.
  pose proof SC as SC0. pose proof (conj SC I) as SCK. destruct SC as (_ & _ & _ & _ & _ & WF).
  unfold SYS_END, PLAN_TAB, FBYTES, SINK in SEP2, SEP3, SEPB.
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD.
  apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC0.
  destruct SC0 as (_ & _ & _ & _ & _ & _ & CD & _ & _ & _ & _ & _).
  rewrite DS in CD. destruct d as [du da dst dcx doff]. unfold desc_ok in OKD.
  cbn [d_used d_acc d_status d_cloexec d_off] in OKD, HP0, HPK |- *.
  unfold desc_cells in CD. cbn [d_used d_acc d_status d_cloexec d_off] in CD.
  replace (AddrUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
  pose proof (conj ERR I) as ERRK. clear ERR.
  pose proof (conj BUF I) as BUFK. clear BUF.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + L); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp);
                          (AddrUS.d_fabsent + 24 * (fd - 3) + 104, AddrUS.d_fabsent + 24 * (fd - 3) + 112)]%Z m) as MU3.
  lstep. lstep. lstep. lstep. lstep.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  release_frame FR ST (bv_unsigned sp).
  try (replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp)).
  apply evt_done. unfold tramp_sys_read_post, READ_DEPTH.
  do 15 eexists. split; [rewrite ?Z_to_bv_land_ones; reflexivity |].
  split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
  lazymatch type of MU3 with munch ?W3 m ?m1 => pose proof (magree_of_munch psegsUS W3 m m1 MU3 WM) as MG3 end.
  split; [| split].
  - unfold FD_BASE.
    refine (sys_cells_set_slot psegsUS AddrUS.d_fabsent _ m _ s (fd - 3) _ WF Hi _ MG3 _ (proj1 SCK) _).
    + unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off].
      destruct OKD as (O1 & O2 & O3 & O4 & O5); repeat split; lia.
    + intros a Ha Hn. unfold PLAN_TAB, SYS_END in Ha. cbn [outside].
      split; [| split; [| exact I]]; [destruct SEP2; lia | lia].
    + unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off]. rewrite ?Z_to_bv_land_ones.
      refine (rwc_at _ _ _ _ _ _ CD). lia.
  - rewrite Z_to_bv_unsigned_id.
    refine (rw_cells_magree psegsUS _ m _ _ _ MG3 (proj1 ERRK) _).
    intros a Ha. cbn [cells_size csize] in Ha. cbn [outside].
    split; [| split; [| exact I]]; [destruct SEP1; lia | destruct SEP3; lia].
  - intro HB.
    refine (rw_cells_magree psegsUS _ m _ _ _ MG3 (proj1 BUFK HB) _).
    intros a Ha. destruct (SEPB HB) as (SB1 & SB2 & SB3). cbn [cells_size csize] in Ha.
    rewrite ?length_map in Ha. cbn [outside].
    split; [| split; [| exact I]]; [destruct SB2; lia | destruct SB1; lia].
Qed.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma zero_last : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j : Z),
  k - j < 4096 -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 31 ->
  rw_cells psegsUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsUS m ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     evt psegsUS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x244))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x21c))) fc None m (seg_rom psegsUS)).
Proof.
  intros until j. intros KJ JK KB K31 ZS MI K.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep.
  eapply (memset_ZnPS Q m F fc) with (D := bv_unsigned buf + j) (n := k - j) (junk := zs).
  1-2: lia.
  1: exact ZS.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC.
  fix_ret.
  lstep. lstep. if_cases KX; zify_cond KX.
  + exfalso. lia.
  + replace (k - j + j) with k by lia.
    replace (bv_unsigned buf + j + (k - j)) with (bv_unsigned buf + k) in MU' by lia.
    eapply K; [exact MU' | exact WM' | exact MI' | exact DC].
Qed.

Lemma zero_loop : forall (Q : machine_state -> Prop) (nn : nat) ra sp gp tp t0 t1 t2 s2 s3 a0 a1 a2 a3 a4 a5 a6 a7
    s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (buf : word)
    (zs : list byte) (k j : Z),
  k - j < 4096 * Z.of_nat nn -> 0 <= j < k -> bv_unsigned buf + k <= 2 ^ 64 -> k < 2 ^ 31 ->
  rw_cells psegsUS m (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) zs] ->
  mem_inv psegsUS m ->
  (forall ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (bv_unsigned buf + j) [CB (Z.to_nat (k - j)) (repeat (Z_to_bv 8 0) (Z.to_nat (k - j)))] ->
     evt psegsUS Q (MS (mkR ra' sp gp tp t0' t1' t2' buf (Z_to_bv 64 k) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2' s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                   F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x244))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 buf (Z_to_bv 64 j) a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x21c))) fc None m (seg_rom psegsUS)).
Proof.
  intros Q nn. induction nn as [| nn IH]; intros until j; intros KJ JK KB K31 ZS MI K.
  { exfalso. cbn [Z.of_nat] in KJ. lia. }
  destruct (Z_lt_le_dec (k - j) 4096) as [KL4 | KG4].
  { eapply zero_last; [exact KL4 | exact JK | exact KB | exact K31 | exact ZS | exact MI | exact K]. }
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  lstep. lstep. lstep. if_cases KC; zify_cond KC.
  - exfalso. lia.
  -  
    lstep. lstep. lstep. lstep. lstep.
    destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf + j) (Z.to_nat (k - j)) zs 4096 ltac:(lia) ZS) as [Z1 Z2].
    eapply (memset_ZnPS Q m F fc) with (D := bv_unsigned buf + j) (n := 4096) (junk := firstn 4096 zs).
    1-2: lia.
    1: exact Z1.
    1: exact MI.
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC.
    pose proof (rw_cells_magree psegsUS _ m m' _ _ (magree_of_munch psegsUS _ m m' MU' WM') Z2) as Z2'.
    specialize (Z2' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
    replace (bv_unsigned buf + j + Z.of_nat 4096) with (bv_unsigned buf + (4096 + j)) in Z2' by lia.
    replace (Z.to_nat (k - j) - 4096)%nat with (Z.to_nat (k - (4096 + j))) in Z2' by lia.
    assert (MUc : munch [(bv_unsigned buf + j, bv_unsigned buf + k)] m m').
    { refine (munch_weaken _ _ m m' _ MU'). intros x [Hx _]. cbn [outside]. split; [lia | exact I]. }
    clear MU' Z1 Z2 ZS.
    fix_ret.
    lstep. lstep. if_cases KX; zify_cond KX.
    +  
      eapply IH with (j := 4096 + j) (zs := skipn 4096 zs).
      1: (rewrite Nat2Z.inj_succ in KJ; lia).
      1-3: lia.
      1: exact Z2'.
      1: exact MI'.
      intros ra'' t0'' t1'' t2'' s2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MU'' WM'' MI'' ZZ.
      pose proof (rw_cells_magree psegsUS _ m' m'' _ _ (magree_of_munch psegsUS _ m' m'' MU'' WM'') DC) as DC'.
      specialize (DC' ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
      replace (bv_unsigned buf + (4096 + j)) with (bv_unsigned buf + j + Z.of_nat 4096) in ZZ by lia.
      pose proof (rw_cells_CB_merge2 psegsUS m'' (bv_unsigned buf + j) _ _ _ _ DC' ZZ) as ZM.
      rewrite <- repeat_app in ZM.
      replace (Z.to_nat 4096 + Z.to_nat (k - (4096 + j)))%nat with (Z.to_nat (k - j)) in ZM by lia.
      eapply K; [| exact (wmono_trans psegsUS _ _ _ WM' WM'') | exact MI'' | exact ZM].
      refine (munch_trans _ _ _ _ MUc (munch_weaken _ _ m' m'' _ MU'')).
      intros x [Hx _]. cbn [outside]. split; [lia | exact I].
    + replace (4096 + j) with k by lia.
      replace (Z.to_nat (k - j)) with (Z.to_nat 4096) in K by lia.
      eapply K; [exact MUc | exact WM' | exact MI' | exact DC].
Qed.

 
Lemma rw_CB_bytes_at : forall segs m A n bs, rw_cells segs m A [CB n bs] -> bytes_at segs m A bs.
Proof. intros segs m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

 
Lemma read_post_trans : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m m' r e' bs s' W ms,
  munch W m m' ->
  (forall x, outside [(bv_unsigned sp - READ_DEPTH, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                      (B, B + L); (errno_addr tp, errno_addr tp + 4)]%Z x -> outside W x) ->
  wmono psegsUS m m' ->
  tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m' r e' bs s' ms ->
  tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo B L junk m r e' bs s' ms.
Proof.
  intros until ms. intros MU HW WM HP. unfold tramp_sys_read_post in HP |- *.
  destruct HP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'' &
                  EQ & MU' & WM' & MI' & ST' & SC' & ER' & BF').
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m''.
  split; [exact EQ |]. split; [exact (munch_trans _ _ _ _ (munch_weaken _ _ m m' HW MU) MU') |].
  split; [exact (wmono_trans psegsUS _ _ _ WM WM') |].
  exact (conj MI' (conj ST' (conj SC' (conj ER' BF')))).
Qed.

 
Lemma fco_hi : forall s pos k, FILE_MAX <= pos -> 0 <= k -> file_copy_out s pos k = repeat 0 (Z.to_nat k).
Proof.
  intros s pos k HP HK. unfold file_copy_out.
  replace (pos <? FILE_MAX) with false by (symmetry; apply Z.ltb_ge; lia). cbv zeta iota.
  replace (k - 0) with k by lia. unfold slice. change (Z.to_nat 0) with 0%nat. reflexivity.
Qed.

 
Lemma read_copy_hi : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> FILE_MAX <= d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT ->
  d_off d + k < 2 ^ 63 ->
  rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HD HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HD. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  rewrite (fco_hi s (d_off d) k ltac:(unfold FILE_MAX; lia) ltac:(lia)).
  destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  replace (bv_unsigned buf) with (bv_unsigned buf + 0) in BA by lia.
  replace (Z.to_nat k) with (Z.to_nat (k - 0)) in BA by lia.
  lstep. lstep. if_cases KH; zify_cond KH.
  2: { exfalso. pose proof (shiftr20_eq (d_off d) ltac:(lia) KH). lia. }
  lstep.
  eapply (zero_loop _ (S (Z.to_nat (k / 4096)))) with (j := 0) (zs := firstn (Z.to_nat (k - 0)) junk).
  1: (rewrite Nat2Z.inj_succ, Z2Nat.id by (apply Z.div_pos; lia); Z.div_mod_to_equations; lia).
  1-3: lia.
  1: exact BA.
  1: exact MI.
  intros ra' t0' t1' t2' s2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MUz WMz MIz ZZ.
  replace (bv_unsigned buf + 0) with (bv_unsigned buf) in MUz, ZZ by lia.
  replace (Z.to_nat (k - 0)) with (Z.to_nat k) in ZZ by lia.
  pose proof (magree_of_munch psegsUS _ m m' MUz WMz) as MG.
  assert (SC' : sys_cells psegsUS AddrUS.d_fabsent m' s).
  { apply (sys_cells_magree psegsUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. unfold PLAN_TAB, SYS_END in Hx. cbn [outside]. split; [lia | exact I]. }
  assert (ERR' : rw_cells psegsUS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (FR' : rw_cells psegsUS m' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (BZ' : rw_cells psegsUS m' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (ST' : stk psegsUS m' lo (bv_unsigned sp - 48)).
  { eapply stk_transport_mrd; [exact ST | exact MUz | exact WMz |].
    intros x Hx. destruct (Z_lt_le_dec x (bv_unsigned buf)) as [L1 | L1]; [left; cbn [outside]; split; [lia | exact I] |].
    destruct (Z_lt_le_dec x (bv_unsigned buf + k)) as [L2 | L2].
    - right. apply (rw_cells_mrd m' _ _ x ZZ). cbn [cells_size csize]. lia.
    - left. cbn [outside]. split; [lia | exact I]. }
  eapply evt_mono.
  - eapply read_tail with (bs := repeat 0 (Z.to_nat k)) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MIz | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | idtac].
    all: try (rewrite repeat_length; lia).
    all: try lia.
    + intros _. rewrite repeat_length, map_repeat.
      apply (proj2 (rw_cells_app psegsUS m' (bv_unsigned buf) [CB (Z.to_nat k) (repeat (Z_to_bv 8 0) (Z.to_nat k))] _)).
      split; [exact ZZ |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_trans; [exact MUz | | exact WMz | exact HP].
    intros x Hx. cbn [outside] in Hx |- *. split; [lia | exact I].
Qed.

 
Lemma fco_lo : forall s pos k, 0 <= pos < FILE_MAX ->
  map (Z_to_bv 8) (file_copy_out s pos k) =
  firstn (Z.to_nat (zmin (FILE_MAX - pos) k)) (skipn (Z.to_nat pos) (map (Z_to_bv 8) (s_bytes s))) ++
  repeat (Z_to_bv 8 0) (Z.to_nat (k - zmin (FILE_MAX - pos) k)).
Proof.
  intros s pos k HP. unfold file_copy_out.
  replace (pos <? FILE_MAX) with true by (symmetry; apply Z.ltb_lt; lia). cbv zeta iota.
  unfold slice. rewrite map_app, map_firstn', map_skipn', map_repeat. reflexivity.
Qed.

Lemma fco_len : forall s pos k, 0 <= pos -> 0 <= k -> length (s_bytes s) = Z.to_nat FILE_MAX ->
  length (file_copy_out s pos k) = Z.to_nat k.
Proof.
  intros s pos k HP HK HL. unfold file_copy_out, slice, zmin, FILE_MAX in *.
  rewrite length_app, repeat_length, length_firstn, length_skipn, HL.
  destruct (Z.ltb_spec pos 1048576); [destruct (Z.ltb_spec (1048576 - pos) k) |]; lia.
Qed.

 
Lemma memcpy_ZnPS_w : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 dst : word)
    (Sr n : Z) (src junk : list byte),
  bv_unsigned dst + n <= 2^64 -> 0 <= Sr < 2^64 -> Sr + n <= 2^64 -> 0 <= n < 2^64 ->
  bytes_at psegsUS m Sr src -> length src = Z.to_nat n -> rw_cells psegsUS m (bv_unsigned dst) [CB (Z.to_nat n) junk] ->
  (Sr + n <= bv_unsigned dst \/ bv_unsigned dst + n <= Sr) -> mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
     munch [(bv_unsigned dst, bv_unsigned dst + n)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' (bv_unsigned dst) [CB (Z.to_nat n) src] -> bytes_at psegsUS m' Sr src ->
     evt psegsUS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 dst a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 dst (Z_to_bv 64 Sr) (Z_to_bv 64 n) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memcpy) fc None m (seg_rom psegsUS)).
Proof.
  intros until junk. intros DH S0 SH N0 SRC LEN DST SEP MI K.
  pose proof (bv_unsigned_in_range 64 dst) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  rewrite <- (Z_to_bv_unsigned_id dst).
  eapply memcpy_ZnPS; [lia | lia | lia | lia | lia | exact SRC | exact LEN | exact DST | exact SEP | exact MI |].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DC SB.
  rewrite (Z_to_bv_unsigned_id dst). exact (K t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' DC SB).
Qed.

 
Lemma read_lo_full : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> k <= FILE_MAX - d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT ->
  rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HD HKF HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HKF. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF0. destruct WF0 as (LB & _).
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof (fd_slot_ok s (fd - 3) WF Hi) as OKD. rewrite DS in OKD. destruct OKD as (_ & _ & _ & _ & OKO).
  pose proof SC as SC1. apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC1.
  destruct SC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CBY & _ & _).
  apply rw_CB_bytes_at in CBY.
  pose proof (InitMem.bytes_at_slice psegsUS m _ _ (Z.to_nat (d_off d)) (Z.to_nat k) CBY
                ltac:(rewrite length_map, LB; unfold FILE_MAX; lia)) as SL.
  rewrite Z2Nat.id in SL by lia. unfold FBYTES in SL.
  destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  lstep. lstep. if_cases KH; zify_cond KH.
  1: { exfalso. pose proof (shiftr20_ne (d_off d) ltac:(lia) KH). lia. }
  lstep. lstep. lstep. lstep. if_cases KM; zify_cond KM.
  1: { exfalso. lia. }
  lstep. lstep. lstep. lstep. lstep. lstep. lstep.
  eapply (memcpy_ZnPS_w _ m F fc) with (Sr := AddrUS.d_fabsent - 1052672 + d_off d) (n := k)
    (src := firstn (Z.to_nat k) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))
    (junk := firstn (Z.to_nat k) junk).
  1-4: lia.
  1: exact SL.
  1: (rewrite length_firstn, length_skipn, length_map, LB; unfold FILE_MAX; lia).
  1: exact BA.
  1: lia.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB.
  fix_ret.
  lstep. if_cases KZ; zify_cond KZ.
  1: { exfalso. lia. }
  lstep.
  pose proof (magree_of_munch psegsUS _ m m' MU' WM') as MG.
  assert (SC' : sys_cells psegsUS AddrUS.d_fabsent m' s).
  { apply (sys_cells_magree psegsUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. unfold PLAN_TAB, SYS_END in Hx. cbn [outside]. split; [lia | exact I]. }
  assert (ERR' : rw_cells psegsUS m' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (FR' : rw_cells psegsUS m' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (BZ' : rw_cells psegsUS m' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsUS _ m m' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (ST' : stk psegsUS m' lo (bv_unsigned sp - 48)).
  { eapply stk_transport_mrd; [exact ST | exact MU' | exact WM' |].
    intros x Hx. destruct (Z_lt_le_dec x (bv_unsigned buf)) as [L1 | L1]; [left; cbn [outside]; split; [lia | exact I] |].
    destruct (Z_lt_le_dec x (bv_unsigned buf + k)) as [L2 | L2].
    - right. apply (rw_cells_mrd m' _ _ x DC). cbn [cells_size csize]. lia.
    - left. cbn [outside]. split; [lia | exact I]. }
  assert (ZM : zmin (FILE_MAX - d_off d) k = k)
    by (unfold zmin, FILE_MAX; replace (1048576 - d_off d <? k) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  eapply evt_mono.
  - eapply read_tail with (bs := file_copy_out s (d_off d) k) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MI' | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | idtac].
    all: try (rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB); lia).
    all: try lia.
    + intros _. rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB).
      rewrite (fco_lo s (d_off d) k ltac:(unfold FILE_MAX; lia)), ZM, Z.sub_diag.
      change (repeat (Z_to_bv 8 0) (Z.to_nat 0)) with (@nil byte). rewrite app_nil_r.
      apply (proj2 (rw_cells_app psegsUS m' (bv_unsigned buf) [CB (Z.to_nat k) _] _)).
      split; [exact DC |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_trans; [exact MU' | | exact WM' | exact HP].
    intros x Hx. cbn [outside] in Hx |- *. split; [lia | exact I].
Qed.

 
Lemma read_lo_part : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d < FILE_MAX -> FILE_MAX - d_off d < k -> k <= L ->
  L <= MAX_RW_COUNT ->
  rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HD HKF HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3, SB1. unfold FILE_MAX in HD, HKF. unfold MAX_RW_COUNT in HLM.
  pose proof (bv_unsigned_in_range 64 buf) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 64) with (2 ^ 64) in BR.
  pose proof (rw_cells_bound _ _ _ _ BUF) as BB. cbn [cells_size csize Nat.add] in BB. rewrite Nat.add_0_r in BB.
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & WF).
  pose proof WF as WF0. destruct WF0 as (LB & _).
  assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
  pose proof SC as SC1. apply (proj1 (sys_cells_slot psegsUS AddrUS.d_fabsent m s (fd - 3) WF Hi)) in SC1.
  destruct SC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CBY & _ & _).
  apply rw_CB_bytes_at in CBY.
  pose proof (InitMem.bytes_at_slice psegsUS m _ _ (Z.to_nat (d_off d)) (Z.to_nat (1048576 - d_off d)) CBY
                ltac:(rewrite length_map, LB; unfold FILE_MAX; lia)) as SL.
  rewrite Z2Nat.id in SL by lia. unfold FBYTES in SL.
  destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf) (Z.to_nat L) junk (Z.to_nat k) ltac:(lia) BUF) as [BA BZ].
  destruct (rw_cells_CB_split2 psegsUS m (bv_unsigned buf) (Z.to_nat k) _ (Z.to_nat (1048576 - d_off d)) ltac:(lia) BA)
    as [BC BD].
  lstep. lstep. if_cases KH; zify_cond KH.
  1: { exfalso. pose proof (shiftr20_ne (d_off d) ltac:(lia) KH). lia. }
  lstep. lstep. lstep. lstep. if_cases KM; zify_cond KM.
  2: { exfalso. lia. }
  lstep. lstep. lstep. lstep. lstep. lstep.
  eapply (memcpy_ZnPS_w _ m F fc) with (Sr := AddrUS.d_fabsent - 1052672 + d_off d) (n := 1048576 - d_off d)
    (src := firstn (Z.to_nat (1048576 - d_off d)) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))
    (junk := firstn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk)).
  1-4: lia.
  1: exact SL.
  1: (rewrite length_firstn, length_skipn, length_map, LB; unfold FILE_MAX; lia).
  1: exact BC.
  1: lia.
  1: exact MI.
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' DC SB.
  fix_ret.
  lstep. if_cases KZ; zify_cond KZ.
  2: { exfalso. lia. }
  pose proof (magree_of_munch psegsUS _ m m' MU' WM') as MG1.
  assert (BD' : rw_cells psegsUS m' (bv_unsigned buf + (1048576 - d_off d))
                  [CB (Z.to_nat (k - (1048576 - d_off d))) (skipn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk))]).
  { replace (Z.to_nat (k - (1048576 - d_off d))) with (Z.to_nat k - Z.to_nat (1048576 - d_off d))%nat by lia.
    replace (bv_unsigned buf + (1048576 - d_off d)) with (bv_unsigned buf + Z.of_nat (Z.to_nat (1048576 - d_off d))) by lia.
    refine (rw_cells_magree psegsUS _ m m' _ _ MG1 BD _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  eapply (zero_loop _ (S (Z.to_nat (k / 4096)))) with (j := 1048576 - d_off d)
    (zs := skipn (Z.to_nat (1048576 - d_off d)) (firstn (Z.to_nat k) junk)).
  1: (rewrite Nat2Z.inj_succ, Z2Nat.id by (apply Z.div_pos; lia); Z.div_mod_to_equations; lia).
  1-3: lia.
  1: exact BD'.
  1: exact MI'.
  intros ra' t0'' t1'' t2'' s2' a0' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m'' MUz WMz MIz ZZ.
  assert (MUa : munch [(bv_unsigned buf, bv_unsigned buf + k)] m m'').
  { refine (munch_trans _ _ _ _ (munch_weaken _ _ m m' _ MU') (munch_weaken _ _ m' m'' _ MUz)).
    all: intros x [Hx _]; cbn [outside]; split; [lia | exact I]. }
  pose proof (wmono_trans psegsUS _ _ _ WM' WMz) as WMa.
  pose proof (magree_of_munch psegsUS _ m m'' MUa WMa) as MG.
  assert (SC' : sys_cells psegsUS AddrUS.d_fabsent m'' s).
  { apply (sys_cells_magree psegsUS _ _ m _ _ MG); [| exact SC].
    intros x Hx. unfold PLAN_TAB, SYS_END in Hx. cbn [outside]. split; [lia | exact I]. }
  assert (ERR' : rw_cells psegsUS m'' (errno_addr tp) [C4 errv]).
  { refine (rw_cells_magree psegsUS _ m m'' _ _ MG ERR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (FR' : rw_cells psegsUS m'' (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra]).
  { refine (rw_cells_magree psegsUS _ m m'' _ _ MG FR _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (BZ' : rw_cells psegsUS m'' (bv_unsigned buf + Z.of_nat (Z.to_nat k))
                  [CB (Z.to_nat L - Z.to_nat k) (skipn (Z.to_nat k) junk)]).
  { refine (rw_cells_magree psegsUS _ m m'' _ _ MG BZ _). intros x Hx. cbn [cells_size csize] in Hx. cbn [outside].
    split; [lia | exact I]. }
  assert (DC' : rw_cells psegsUS m'' (bv_unsigned buf)
                  [CB (Z.to_nat (1048576 - d_off d))
                      (firstn (Z.to_nat (1048576 - d_off d)) (skipn (Z.to_nat (d_off d)) (map (Z_to_bv 8) (s_bytes s))))]).
  { refine (rw_cells_magree psegsUS _ m' m'' _ _ (magree_of_munch psegsUS _ m' m'' MUz WMz) DC _).
    intros x Hx. cbn [cells_size csize] in Hx. cbn [outside]. split; [lia | exact I]. }
  replace (bv_unsigned buf + (1048576 - d_off d)) with (bv_unsigned buf + Z.of_nat (Z.to_nat (1048576 - d_off d))) in ZZ
    by lia.
  pose proof (rw_cells_CB_merge2 psegsUS m'' (bv_unsigned buf) _ _ _ _ DC' ZZ) as BK.
  replace (Z.to_nat (1048576 - d_off d) + Z.to_nat (k - (1048576 - d_off d)))%nat with (Z.to_nat k) in BK by lia.
  assert (ST' : stk psegsUS m'' lo (bv_unsigned sp - 48)).
  { eapply stk_transport_mrd; [exact ST | exact MUa | exact WMa |].
    intros x Hx. destruct (Z_lt_le_dec x (bv_unsigned buf)) as [L1 | L1]; [left; cbn [outside]; split; [lia | exact I] |].
    destruct (Z_lt_le_dec x (bv_unsigned buf + k)) as [L2 | L2].
    - right. apply (rw_cells_mrd m'' _ _ x BK). cbn [cells_size csize]. lia.
    - left. cbn [outside]. split; [lia | exact I]. }
  assert (ZM : zmin (FILE_MAX - d_off d) k = 1048576 - d_off d)
    by (unfold zmin, FILE_MAX; replace (1048576 - d_off d <? k) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  eapply evt_mono.
  - eapply read_tail with (bs := file_copy_out s (d_off d) k) (L := L) (junk := junk).
    all: first [exact FIN | exact DS | exact SC' | exact ERR' | exact ST' | exact LO | exact FR' | exact MIz | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | idtac].
    all: try (rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB); lia).
    all: try lia.
    + intros _. rewrite (fco_len s (d_off d) k ltac:(lia) ltac:(lia) LB).
      rewrite (fco_lo s (d_off d) k ltac:(unfold FILE_MAX; lia)), ZM.
      apply (proj2 (rw_cells_app psegsUS m'' (bv_unsigned buf) [CB (Z.to_nat k) _] _)).
      split; [exact BK |]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact BZ'.
    + intros _. unfold SYS_END, PLAN_TAB. split; [exact SB1 |]. split; [exact SB2 | exact SB3].
  - intros ms' HP. eapply read_post_trans; [exact MUa | | exact WMa | exact HP].
    intros x Hx. cbn [outside] in Hx |- *. split; [lia | exact I].
Qed.

 
Lemma read_copy : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L k lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> 1 <= k <= L -> L <= MAX_RW_COUNT -> d_off d + k < 2 ^ 63 ->
  rw_cells psegsUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsUS AddrUS.d_fabsent m s ->
  rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
  stk psegsUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 48 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - 48 \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  evt psegsUS (tramp_sys_read_post psegsUS AddrUS.d_fabsent ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) a2 a3 a4 a5 a6 a7 s2
               (Z_to_bv 64 (AddrUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sys_read + 0x1d4))) fc None m (seg_rom psegsUS)).
Proof.
  intros until d. intros FIN DS HD HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3.
  destruct (Z_lt_le_dec (d_off d) FILE_MAX) as [D1 | D1].
  2: exact (read_copy_hi ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
              fd L k lo junk s0o s1o s2o s3o s4o d FIN DS D1 HK HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3).
  destruct (Z_lt_le_dec (FILE_MAX - d_off d) k) as [D2 | D2].
  - exact (read_lo_part ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
             fd L k lo junk s0o s1o s2o s3o s4o d FIN DS (conj HD D1) D2 (proj2 HK) HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3
             SB1 SB2 SB3).
  - exact (read_lo_full ra sp gp tp t0 t1 t2 s1 s2 a0 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s errv buf
             fd L k lo junk s0o s1o s2o s3o s4o d FIN DS HD D2 HK HLM BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3).
Qed.

 
Lemma buf_nil_split : forall m B L junk, rw_cells psegsUS m B [CB L junk] -> rw_cells psegsUS m B [CB 0 []; CB L junk].
Proof.
  intros m B L junk R. destruct (rw_cells_CB_split2 psegsUS m B L junk 0 ltac:(lia) R) as [R1 R2].
  apply (proj2 (rw_cells_app psegsUS m B [CB 0 []] [CB L junk])). split; [exact R1 |].
  cbn [cells_size csize]. rewrite Nat.sub_0_r in R2. exact R2.
Qed.

 
Lemma fco_zero : forall s pos, file_copy_out s pos 0 = [].
Proof.
  intros s pos. unfold file_copy_out. destruct (Z.ltb_spec pos FILE_MAX); cbv zeta iota.
  - unfold zmin. replace (FILE_MAX - pos <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - reflexivity.
Qed.

 
Definition m2model (z doff n : Z) : Z :=
  let m1 := if (0 <=? doff) && (doff <? z) then z - doff else 0 in if m1 >? n then n else m1.

Lemma m2model_range : forall z doff n, 0 <= z < 2 ^ 64 -> 0 <= n -> 0 <= m2model z doff n <= n.
Proof.
  intros z doff n HZ HN. unfold m2model. cbv zeta.
  destruct ((0 <=? doff) && (doff <? z)) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
    destruct (Z.gtb_spec (z - doff) n); lia.
  - destruct (Z.gtb_spec 0 n); lia.
Qed.

Lemma m2model_neg : forall z doff n, doff < 0 -> 0 <= n -> m2model z doff n = 0.
Proof.
  intros z doff n HD HN. unfold m2model. cbv zeta.
  replace (0 <=? doff) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
  destruct (Z.gtb_spec 0 n); lia.
Qed.

Lemma cnt1 : forall z doff n, 0 <= z < 2 ^ 64 -> - 2 ^ 63 <= doff < 2 ^ 63 -> 0 <= n < 2 ^ 63 ->
  mval_c z doff < n -> Z.land (sgn_mask doff) (mval_c z doff) = m2model z doff n.
Proof.
  intros z doff n HZ HD HN H. destruct (Z_lt_le_dec doff 0) as [DN | DP].
  - rewrite (sgn_mask_neg doff ltac:(lia)), Z.land_0_l. symmetry. apply m2model_neg; lia.
  - rewrite (sgn_mask_pos doff ltac:(lia)). rewrite (mval_c_ok z doff ltac:(lia) HZ) in H |- *.
    unfold m2model. cbv zeta.
    destruct ((0 <=? doff) && (doff <? z)) eqn:E.
    + apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
      rewrite land_ones_l by lia. replace (z - doff >? n) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      reflexivity.
    + change (Z.land 18446744073709551615 0) with 0. replace (0 >? n) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

Lemma cnt2 : forall z doff n, 0 <= z < 2 ^ 64 -> - 2 ^ 63 <= doff < 2 ^ 63 -> 0 <= n < 2 ^ 63 ->
  n <= mval_c z doff -> Z.land (sgn_mask doff) n = m2model z doff n.
Proof.
  intros z doff n HZ HD HN H. destruct (Z_lt_le_dec doff 0) as [DN | DP].
  - rewrite (sgn_mask_neg doff ltac:(lia)), Z.land_0_l. symmetry. apply m2model_neg; lia.
  - rewrite (sgn_mask_pos doff ltac:(lia)). rewrite (mval_c_ok z doff ltac:(lia) HZ) in H.
    rewrite land_ones_l by lia. unfold m2model. cbv zeta.
    destruct ((0 <=? doff) && (doff <? z)) eqn:E.
    + apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2.
      destruct (Z.gtb_spec (z - doff) n); lia.
    + destruct (Z.gtb_spec 0 n); lia.
Qed.

Lemma read_m_m2 : forall s d n, read_m s d n =
  (if m2model (s_size s) (d_off d) n >? MAX_RW_COUNT then MAX_RW_COUNT else m2model (s_size s) (d_off d) n).
Proof. intros. reflexivity. Qed.
