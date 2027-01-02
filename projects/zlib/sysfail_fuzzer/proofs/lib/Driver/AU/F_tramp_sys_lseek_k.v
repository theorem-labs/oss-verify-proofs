(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition cls3_expr (en : Z) : Z :=
  Z.land
    (Z.land
       (bv_swrap 32
          (Z.land
             (bv_swrap 32
                (Z.land en 18446744073709551615 -
                 Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 9))
             18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land (Z.land en 18446744073709551615) 255 * 171) 18446744073709551615) 9) 1)
             18446744073709551615))
       18446744073709551615)
    255.

Lemma cls3_expr_ok : forall en, 0 <= en < 256 -> cls3_expr en = en mod 3.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls3_expr (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition cls3_expr2 (en : Z) : Z :=
  Z.land
    (Z.land
       (bv_swrap 32
          (Z.land
             (bv_swrap 32 (en - Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 9))
             18446744073709551615 -
           Z.land (Z.shiftl (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 9) 1) 18446744073709551615))
       18446744073709551615)
    255.

Lemma cls3_expr2_ok : forall en, 0 <= en < 256 -> cls3_expr2 en = en mod 3.
Proof.
  assert (H : forallb (fun x => Z.eqb (cls3_expr2 (Z.of_nat x)) (Z.of_nat x mod 3)) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  intros en Hen. rewrite forallb_forall in H. specialize (H (Z.to_nat en) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Ltac cls3_in K en EN' :=
  match type of K with
  | ?X = ?c => first [ change X with (cls3_expr en) in K; rewrite (cls3_expr_ok en EN') in K
                     | change X with (cls3_expr2 en) in K; rewrite (cls3_expr2_ok en EN') in K ]
  | ?X <> ?c => first [ change X with (cls3_expr en) in K; rewrite (cls3_expr_ok en EN') in K
                      | change X with (cls3_expr2 en) in K; rewrite (cls3_expr2_ok en EN') in K ]
  end.

 
Lemma s64_land : forall b off, 0 <= b < 2 ^ 64 ->
  s64 (b + m64 off) = (let L := Z.land (b + off) 18446744073709551615 in if L <? 2 ^ 63 then L else L - 2 ^ 64).
Proof.
  intros b off Hb. unfold s64, m64. cbv zeta. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Zplus_mod_idemp_r. reflexivity.
Qed.

 
Lemma s64_land2 : forall a off,
  s64 (m64 a + m64 off) = (let L := Z.land (a + off) 18446744073709551615 in if L <? 2 ^ 63 then L else L - 2 ^ 64).
Proof.
  intros a off. unfold s64, m64. cbv zeta. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. reflexivity.
Qed.

 
Lemma land_en_neg : forall en, (en = -1 \/ 0 <= en < 256) ->
  (9223372036854775808 <= Z.land en 18446744073709551615 <-> en < 0).
Proof.
  intros en H. destruct H as [-> | H]; [vm_compute; split; intro; [reflexivity | discriminate] |].
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Ltac close_err FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 :=
  release_frame FR ST (bv_unsigned sp);
  apply evtF_done; unfold tramp_sys_lseek_post, LSEEK_DEPTH;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split; [| exact ERR];
  apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
  let Ha := fresh "Ha" in
  intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia.

 
Ltac close_ok FR ST sp m MU MU3 WM MI ERR SCK SEP1 SEP2 SEP3 WF Hi OKD CD' s fd :=
  release_frame FR ST (bv_unsigned sp);
  apply evtF_done; unfold tramp_sys_lseek_post, LSEEK_DEPTH;
  do 15 eexists; split; [rewrite ?Z_to_bv_land_ones; reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |]; split;
  [| rewrite Z_to_bv_unsigned_id; exact ERR];
  unfold FD_BASE;
  lazymatch type of MU3 with munch ?W3 m ?m1 =>
    refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m m1 s (fd - 3) _ WF Hi _
              (magree_of_munch psegsAUS W3 m m1 MU3 WM) _ (proj1 SCK) _)
  end;
  [ unfold desc_ok, set_off; cbn [d_used d_acc d_status d_cloexec d_off];
    let O1 := fresh "O" in let O2 := fresh "O" in let O3 := fresh "O" in let O4 := fresh "O" in let O5 := fresh "O" in
    destruct OKD as (O1 & O2 & O3 & O4 & O5);
    lazymatch goal with |- context [Z.land ?x 18446744073709551615] => pose proof (land_ones_range x) end;
    repeat split; lia
  | let a := fresh "a" in let Ha := fresh "Ha" in let Hn := fresh "Hn" in
    intros a Ha Hn; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | unfold desc_cells, set_off; cbn [d_used d_acc d_status d_cloexec d_off]; rewrite Z_to_bv_land_ones;
    refine (rwc_at _ _ _ _ _ _ CD'); lia ].

 
Ltac t_neg X MODEL :=
  replace (Z.land X 18446744073709551615 <? 2 ^ 63) with false in MODEL by (symmetry; apply Z.ltb_ge; lia);
  replace (Z.land X 18446744073709551615 - 2 ^ 64 <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; lia);
  cbv iota in MODEL; injection MODEL as <- <- <-.

Ltac t_pos X MODEL :=
  replace (Z.land X 18446744073709551615 <? 2 ^ 63) with true in MODEL by (symmetry; apply Z.ltb_lt; lia);
  replace (Z.land X 18446744073709551615 <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia);
  cbv iota in MODEL; unfold entry_class in MODEL; change (nclass K_LSEEK) with 3 in MODEL.

Ltac t_em1 en EN KE MODEL :=
  apply (proj1 (land_en_neg en EN)) in KE;
  replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact KE);
  cbv iota in MODEL; change (0 =? 1) with false in MODEL; change (0 =? 2) with false in MODEL; cbv iota in MODEL;
  injection MODEL as <- <- <-.

Ltac t_byte en EN KE EN' MODEL :=
  assert (EN' : 0 <= en < 256)
    by (let E1 := fresh "E1" in
        destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in KE; discriminate KE | exact E1]);
  replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia); cbv iota in MODEL.

Ltac t_cls2 KC2 en EN' MODEL :=
  cls3_in KC2 en EN'; rewrite KC2 in MODEL; cbv iota in MODEL; injection MODEL as <- <- <-.

Ltac t_cls0 KC1 KC2 en EN' MODEL :=
  cls3_in KC1 en EN';
  replace (en mod 3 =? 1) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC1);
  replace (en mod 3 =? 2) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KC2);
  cbv iota in MODEL; injection MODEL as <- <- <-.

Ltac t_cls1 KC1 en EN' MODEL :=
  cls3_in KC1 en EN'; rewrite KC1 in MODEL; cbv iota in MODEL; injection MODEL as <- <- <-.



Definition lseek_rest_P (X : sysS -> Z -> Z -> Prop) : Prop :=
  forall (RNG : footprint) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv : word) (fd off whence en lo : Z),
  X s fd whence ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z ->
  a0 = Z_to_bv 64 fd -> (- 2 ^ 31 <= fd < 2 ^ 31)%Z ->
  a1 = Z_to_bv 64 off -> (- 2 ^ 63 <= off < 2 ^ 63)%Z ->
  a2 = Z_to_bv 64 whence -> (- 2 ^ 31 <= whence < 2 ^ 31)%Z ->
  a3 = Z_to_bv 64 en -> (en = -1 \/ 0 <= en < 256)%Z ->
  a5 = Z_to_bv 64 AddrAUS.d_fabsent ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 16 \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let '(r, e', s') := lseek_body s (bv_unsigned errv) fd off whence en in
  evtF psegsAUS RNG (tramp_sys_lseek_post psegsAUS AddrAUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e' s')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_lseek + 0x48))) fc None m (seg_rom psegsAUS)).

 
Definition hid (P : Prop) : Prop := P.
Lemma hid_in : forall P : Prop, P -> hid P.
Proof. intros P H. exact H. Qed.
Ltac hide_arith :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch T with
      | hid _ => fail
      | (Z.land _ _ < _) => idtac
      | (_ <= Z.land _ _ < _) => idtac
      | (_ <= Z.land _ _) => idtac
      | (_ <> _) => idtac
      | (- 2 ^ 31 <= _ < 2 ^ 31) => idtac
      | (- 2 ^ 63 <= _ < 2 ^ 63) => idtac
      | (_ = -1 \/ _) => idtac
      | (_ <= _ < _ /\ _ <= _ < _ /\ _ <= _ < _ /\ _ <= _ < _ /\ _ <= _ < _) => idtac
      end;
      apply hid_in in H
  end.
Ltac unhide := repeat match goal with H : hid _ |- _ => unfold hid in H end.
