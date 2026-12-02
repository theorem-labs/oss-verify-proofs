(*                       the machine pieces of ARM 5 (OP_DEF_TUNE) on the r2 UBSAN pin (api         ,            ,
   lps         ), INLINED in target_run, entry target_run+0x1120 (P_ARM_ENTRY 5 of D17b/DU/Tr2/PSpFrame).
   Route: the 11-15 D17b/DP/Sp/A5PO_head.v (op5_s0 / op5_ops / op5_chain / op5_args / op5_note / op5_post) and the tail
   pieces of D17b/DP/Sp/P_tails.v, carried to the r2 UBSan code (        UBSan section: dsl_step inlined, the plain
   shape): V = SPF+504, frame 1312, band C word SPF+56 = 0xff80, band B words SPF+224 = FNV basis and SPF+256 = FNV prime.
   r2 UBSan differences from the plain ladder: the seven operand bytes come from seven out-of-line calls to dsl_u8
   (the w2-built D17b/DU/Sp/U_u8.dsl_u8_spec), all made before the NULL test; there is no op spill word.
   Read off the frozen UBSan pin (            , symbol + offset):
     +0x1120  add a0,sp,504 ; li a1,0 ; jal want_def                                                  (u5_s0)
     +0x112c  mv s0,a0 ; then 7 x [add a0,sp,504 ; jal dsl_u8 ; mv rX,a0] into s1 s2 s3 s4 s6 s7, the 7th in a0
                                                                                                      (u5_reads)
     +0x1180  beqz s0 -> +0x1d44                                                                      (u5_test)
     +0x1184  ld t2,56(sp) (0xff80) ; the chain 1 + c mod 128 ; the three u16 mod 259 by the reciprocal ; a0..a4 ;
              jal deflateTune                                                                         (u5_args)
     +0x1224  mv s0,a0 ; fmt ; add a0,sp,504 ; a2..a6 = good lazy nice chain rc ; jal dsl_note           (u5_note)
     +0x124c  snez s10,s0 ; j +0x18ac                                                                 (u5_post)
     +0x1d44  li s10,2 ; j +0x18ac                                                                    (u5_skip)
     +0x18ac  add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944                         (u5_t18ac)
     +0x2944  the accounting tail: digest, last_rc, the rc's counter ; to +0x29a0 (P_ARM_EXIT)         (u5_tail) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** r2 UBSan code points of arm 5 (symbol + offset)                    *)
(* ===================================================================== *)
Definition P_U5_ENTRY : Z := (addr! (AddrU.f_target_run + 0x1120)).      (** = P_ARM_ENTRY 5 *)
Definition P_U5_RET_WD : Z := (addr! (AddrU.f_target_run + 0x112c)).     (** ra of the jal want_def *)
Definition P_U5_TEST : Z := (addr! (AddrU.f_target_run + 0x1180)).       (** ra of the 7th jal dsl_u8: the NULL test *)
Definition P_U5_ARGS : Z := (addr! (AddrU.f_target_run + 0x1184)).       (** s live: the arithmetic *)
Definition P_U5_RET_TUNE : Z := (addr! (AddrU.f_target_run + 0x1224)).   (** ra of the jal deflateTune *)
Definition P_U5_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x124c)).   (** ra of the jal dsl_note *)
Definition P_U5_SKIP : Z := (addr! (AddrU.f_target_run + 0x1d44)).       (** want_def gave NULL: rc 2 *)
Definition P_U5_T18AC : Z := (addr! (AddrU.f_target_run + 0x18ac)).      (** the loop registers re-set, then P_ACCT *)
Definition P_U5_FMT : Z := AddrU.a_target_run_36.                         (** "def_tune g=%d l=%d n=%d c=%d rc=%d\n" *)

Lemma P_U5_ENTRY_arm : P_U5_ENTRY = P_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.
Lemma P_U5_ACCT_eq : (addr! (AddrU.f_target_run + 0x2944)) = P_ACCT.
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** the seven operand reads (seven dsl_u8 calls)                      *)
(* ===================================================================== *)
(** V's cell record after [n] dsl_u8 reads, and the [i]-th byte read *)
Fixpoint u5_vs (v : vmc) (n : nat) : vmc :=
  match n with O => v | S n' => set_pc (u5_vs v n') (u8_pc (u5_vs v n')) end.
(** a notation, not a definition: the walk's registers then hold the very term the continuations name (no delta step in
    unification:    's 2 s limit) *)
Notation u5_b v P i := (u8_val (u5_vs v i) P) (only parsing).

Lemma u5_vs_prog : forall v n, mv_prog (u5_vs v n) = mv_prog v.
Proof. intros v n. induction n as [|n IH]; [reflexivity| cbn [u5_vs]; exact IH]. Qed.
Lemma u5_pre_vs : forall vA v P n, u8_pre vA v P -> u8_pre vA (u5_vs v n) P.
Proof. intros vA v P n H. induction n as [|n IH]; [exact H| cbn [u5_vs]; apply u8_pre_next; exact IH]. Qed.
(** keep [u5_vs v n] folded in the walk (its unfolding duplicates V's record n-fold) *)
#[local] Arguments u5_vs : simpl never.
Lemma u5_b_range : forall v P i, 0 <= u5_b v P i < 256.
Proof. intros v P i. apply u8_val_range. Qed.

(** the values the arm passes to deflateTune (the 11-15 t5_good / t5_chain) *)
Definition u5_good (lo hi : Z) : Z := (lo + 256 * hi) mod 259.
Definition u5_chain (c : Z) : Z := 1 + c mod 128.

(** the u16 mod 259 by clang's reciprocal, SYMBOLICALLY (     no 2 s sentence; the 11-15 t5_cases2 enumerated 65536 cases).
    The r2 UBSan code: [sllw hi,8 ; or lo] (the u16 x), [mul x,64777 ; srlw 24] (the quotient), [mul 259 ; sub ; and 0xffff].
    The one arithmetic fact: x * 64777 = 2^24 * (x / 259) + (27 * (x / 259) + 64777 * (x mod 259)), the last term < 2^24. *)
Lemma u5_l64 : forall y, 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof. intros y H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma u5_l16 : forall y, 0 <= y < 2^16 -> Z.land y 65535 = y.
Proof. intros y H. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma u5_w32 : forall y, 0 <= y < 2^32 -> bv_wrap 32 y = y.
Proof. intros y H. unfold bv_wrap. assert (E : bv_modulus 32 = 2^32) by reflexivity. rewrite E. apply Z.mod_small. exact H. Qed.
Lemma u5_sw32 : forall y, -2^31 <= y < 2^31 -> bv_swrap 32 y = y.
Proof.
  intros y H. unfold bv_swrap, bv_wrap.
  assert (E1 : bv_modulus 32 = 2^32) by reflexivity. assert (E2 : bv_half_modulus 32 = 2^31) by reflexivity.
  rewrite E1, E2. rewrite Z.mod_small by lia. lia.
Qed.
Lemma u5_lor : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (bv_swrap 32 (Z.shiftl hi 8)) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite u5_sw32 by lia. rewrite u5_l64 by lia. apply lor_bytes; lia.
Qed.
Lemma u5_recip : forall x, 0 <= x < 65536 -> Z.shiftr (x * 64777) 24 = x / 259.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 24) with 16777216.
  pose proof (Z.div_mod x 259 ltac:(lia)) as E. pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R.
  set (q := x / 259) in *. set (r := x mod 259) in *. clearbody q r.
  symmetry. apply (Z.div_unique (x * 64777) 16777216 q (27 * q + 64777 * r)); [left; lia| lia].
Qed.

(** [e = u5_good lo hi] for the register term [e] zstep leaves (a function of the bytes [lo], [hi]) *)
Ltac u5_good_solve lo hi :=
  unfold u5_good;
  rewrite !(u5_lor lo hi) by lia;
  let x := fresh "x" in
  set (x := lo + 256 * hi);
  let HX := fresh "HX" in
  assert (HX : 0 <= x < 65536) by (unfold x; lia);
  clearbody x;
  rewrite (u5_l64 (x * 64777)) by lia;
  rewrite (u5_w32 (x * 64777)) by lia;
  rewrite (u5_recip x HX);
  let E := fresh "E" in let R := fresh "R" in
  pose proof (Z.div_mod x 259 ltac:(lia)) as E; pose proof (Z.mod_pos_bound x 259 ltac:(lia)) as R;
  rewrite (u5_sw32 (x / 259)) by lia;
  rewrite ?(u5_l64 (x / 259)) by lia;
  rewrite ?(u5_l64 (x / 259 * 259)) by lia;
  rewrite ?(u5_l64 (x + - (x / 259 * 259))) by lia;
  rewrite (u5_l16 (x + - (x / 259 * 259))) by lia;
  lia.
(** rewrite the register value(s) that are [u5_good lo hi]: the [and ..,0xffff] results holding [hi << 8] *)
Ltac u5_good_fix lo hi :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with Z.land _ 65535 => idtac end;
      lazymatch e with context [Z.shiftl hi 8] => idtac end;
      let H := fresh "H5" in
      assert (H : e = u5_good lo hi) by (u5_good_solve lo hi);
      rewrite H; clear H
    end
  end.
(** the same for the chain byte (the 11-15 t5_find1) *)
Ltac u5_find1 x :=
  lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) =>
    match R with context [Z_to_bv 64 ?e] =>
      lazymatch e with x => fail | _ => idtac end;
      lazymatch e with context [x] => idtac end;
      lazymatch e with u5_chain _ => fail | _ => idtac end;
      let f := eval pattern x in e in
      lazymatch f with ?g _ =>
        let H := fresh "H5" in
        pose proof (byte_cases (fun a => Z.eqb (g a) (u5_chain a)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as H;
        cbv beta in H; apply Z.eqb_eq in H; rewrite H; clear H
      end
    end
  end.

(* ===================================================================== *)
(** ** the pieces                                                        *)
(* ===================================================================== *)
(** +0x1120: want_def(V, NULL) *)
Lemma u5_s0 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 0) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_want_def) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U5_ENTRY, P_U5_RET_WD in *.
  (* add a0,sp,504 ; li a1,0 ; jal want_def *)
  zstep. zstep. zstep. exact K.
Qed.

(** one [jal dsl_u8] with V at [vA]: apply the w2-built U_u8.dsl_u8_spec and come back at its ra *)
Ltac u5_call V PB MI PRE :=
  eapply evt_cut; [ eapply dsl_u8_spec; [exact V| exact PB| exact MI| exact PRE] | ];
  let ms := fresh "ms" in let PO := fresh "PO" in
  intros ms PO; unfold dsl_u8_post in PO;
  destruct PO as (?y11 & ?y12 & ?y13 & ?mN & -> & ?MUc & ?WMc & ?MIc & ?Vc & ?PBc);
  rewrite ?ret_pc_even by (cbn; lia).

Definition P_U5_R3 : Z := (addr! (AddrU.f_target_run + 0x1150)).         (** ra of the 3rd jal dsl_u8 *)

(** +0x112c: s0 := pv ; the first three dsl_u8 reads into s1, s2 and a0 *)
Lemma u5_reads_a : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 3) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_R3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (u5_b v P 0))
                      (Z_to_bv 64 (u5_b v P 2)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u5_b v P 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_R3) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K. unfold P_U5_RET_WD, P_U5_R3 in *.
  pose proof (fun n => u5_pre_vs (SP + 504) v P n PRE) as PREn.
  assert (PBn : forall m0 n, u8ro psegs m0 (mv_prog v) P -> u8ro psegs m0 (mv_prog (u5_vs v n)) P)
    by (intros m0 n H; rewrite u5_vs_prog; exact H).
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call V0 (PBn m 0%nat PB0) MI0 (PREn 0%nat).
  change (set_pc (u5_vs v 0) (u8_pc (u5_vs v 0))) with (u5_vs v 1) in Vc.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc (PBn _ 1%nat PBc) MIc (PREn 1%nat).
  change (set_pc (u5_vs v 1) (u8_pc (u5_vs v 1))) with (u5_vs v 2) in Vc0.
  (* mv s2,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc0 (PBn _ 2%nat PBc0) MIc0 (PREn 2%nat).
  change (set_pc (u5_vs v 2) (u8_pc (u5_vs v 2))) with (u5_vs v 3) in Vc1.
  rewrite ?u5_vs_prog in PBc1.
  pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ MUc MUc0) MUc1) as MU.
  pose proof (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WMc WMc0) WMc1) as WM.
  exact (K _ _ _ _ Vc1 PBc1 MIc1 MU WM).
Qed.

(** +0x1150: the last four dsl_u8 reads into s3, s4, s6, s7 and a0 *)
Lemma u5_reads_b : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) (u5_vs v 3) -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 7) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_TEST) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9
                      (Z_to_bv 64 (u5_b v P 6)) y11 y12 y13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 (u5_b v P 2)) (Z_to_bv 64 (u5_b v P 3)) x21
                      (Z_to_bv 64 (u5_b v P 4)) (Z_to_bv 64 (u5_b v P 5)) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_TEST) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (u5_b v P 2)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_R3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K. unfold P_U5_R3, P_U5_TEST in *.
  pose proof (fun n => u5_pre_vs (SP + 504) v P n PRE) as PREn.
  assert (PBn : forall m0 n, u8ro psegs m0 (mv_prog v) P -> u8ro psegs m0 (mv_prog (u5_vs v n)) P)
    by (intros m0 n H; rewrite u5_vs_prog; exact H).
  (* mv s3,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call V0 (PBn m 3%nat PB0) MI0 (PREn 3%nat).
  change (set_pc (u5_vs v 3) (u8_pc (u5_vs v 3))) with (u5_vs v 4) in Vc.
  (* mv s4,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc (PBn _ 4%nat PBc) MIc (PREn 4%nat).
  change (set_pc (u5_vs v 4) (u8_pc (u5_vs v 4))) with (u5_vs v 5) in Vc0.
  (* mv s6,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc0 (PBn _ 5%nat PBc0) MIc0 (PREn 5%nat).
  change (set_pc (u5_vs v 5) (u8_pc (u5_vs v 5))) with (u5_vs v 6) in Vc1.
  (* mv s7,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  u5_call Vc1 (PBn _ 6%nat PBc1) MIc1 (PREn 6%nat).
  change (set_pc (u5_vs v 6) (u8_pc (u5_vs v 6))) with (u5_vs v 7) in Vc2.
  rewrite ?u5_vs_prog in PBc2.
  pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ (munch_trans _ _ _ _ MUc MUc0) MUc1) MUc2) as MU.
  pose proof (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ (wmono_trans _ _ _ _ WMc WMc0) WMc1) WMc2) as WM.
  exact (K _ _ _ _ Vc2 PBc2 MIc2 MU WM).
Qed.

(** +0x112c: s0 := pv ; the seven dsl_u8 reads into s1 s2 s3 s4 s6 s7 and a0 *)
Lemma u5_reads : forall (Q : machine_state -> Prop) (SP pv : Z) (v : vmc) (P : list byte) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (y11 y12 y13 : word),
     VAT psegs m' (SP + 504) (u5_vs v 7) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_TEST) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (u5_b v P 0))
                      (Z_to_bv 64 (u5_b v P 6)) y11 y12 y13 x14 x15 x16 x17
                      (Z_to_bv 64 (u5_b v P 1)) (Z_to_bv 64 (u5_b v P 2)) (Z_to_bv 64 (u5_b v P 3)) x21
                      (Z_to_bv 64 (u5_b v P 4)) (Z_to_bv 64 (u5_b v P 5)) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U5_TEST) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V0 PB0 MI0 PRE K.
  apply (u5_reads_a Q SP pv v P m F fc); [exact SP0| exact SPB| exact V0| exact PB0| exact MI0| exact PRE|].
  intros m1 z11 z12 z13 V1 PB1 MI1 MU1 WM1.
  apply (u5_reads_b Q SP pv v P m1 F fc); [exact SP0| exact SPB| exact V1| exact PB1| exact MI1| exact PRE|].
  intros m2 w11 w12 w13 V2 PB2 MI2 MU2 WM2.
  exact (K m2 w11 w12 w13 V2 PB2 MI2 (munch_trans _ _ _ _ MU1 MU2) (wmono_trans _ _ _ _ WM1 WM2)).
Qed.

(** +0x1180: beqz s0 -> +0x1d44 *)
Lemma u5_test : forall (Q : machine_state -> Prop) (pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= pv < 2^64 ->
  (pv = 0 -> evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_SKIP) fc None m (seg_rom psegs))) ->
  (pv <> 0 -> evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ARGS) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_TEST) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PVR KS KL. unfold P_U5_TEST, P_U5_SKIP, P_U5_ARGS in *.
  zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_t B. try clear B. exact (KS eq_refl).
  - br_f B. try clear B. exact (KL PNZ).
Qed.

(** +0x1184: the chain 1 + c mod 128 ; the three u16 mod 259 ; s1..s4 and a0..a4 ; jal deflateTune(s, good, lazy, nice, chain) *)
Lemma u5_args : forall (Q : machine_state -> Prop) (SP pv b0 b1 b2 b3 b4 b5 b6 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + P_BANDC_OFF) (const_cellsC SP) ->
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 -> 0 <= b5 < 256 -> 0 <= b6 < 256 ->
  (forall (z5 z6 z15 z16 z17 : word),
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_TUNE) (Z_to_bv 64 SP) x3 x4 z5 z6 (Z_to_bv 64 0xff80) (Z_to_bv 64 pv) (Z_to_bv 64 (u5_chain b6))
                      (Z_to_bv 64 pv) (Z_to_bv 64 (u5_good b0 b1)) (Z_to_bv 64 (u5_good b2 b3)) (Z_to_bv 64 (u5_good b4 b5))
                      (Z_to_bv 64 (u5_chain b6)) z15 z16 z17
                      (Z_to_bv 64 (u5_good b0 b1)) (Z_to_bv 64 (u5_good b2 b3)) (Z_to_bv 64 (u5_good b4 b5)) x21
                      (Z_to_bv 64 b4) (Z_to_bv 64 b5) x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 AddrU.f_deflateTune) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) (Z_to_bv 64 b6) x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) (Z_to_bv 64 b2) (Z_to_bv 64 b3) x21 (Z_to_bv 64 b4) (Z_to_bv 64 b5) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_ARGS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI BC RB0 RB1 RB2 RB3 RB4 RB5 RB6 K. unfold P_U5_ARGS, P_U5_RET_TUNE in *.
  unfold const_cellsC, P_BANDC_OFF in BC.
  (* +0x1184 .. +0x1220: 40 instructions, the last the jal *)
  do 20 zstep.
  do 20 zstep.
  u5_good_fix b0 b1. u5_good_fix b2 b3. u5_good_fix b4 b5. u5_find1 b6.
  apply K.
Qed.

(** +0x1224: back from deflateTune (rc in a0): s0 := rc ; dsl_note(V, fmt, good, lazy, nice, chain, rc) *)
Lemma u5_note : forall (Q : machine_state -> Prop) (SP : Z) (g l n c rc : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U5_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 rc c (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U5_FMT) g l n c rc x17
                   g l n x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrU.f_dsl_note) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 c rc x11 x12 x13 x14 x15 x16 x17
                   g l n x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_TUNE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U5_RET_TUNE, P_U5_RET_NOTE, P_U5_FMT in *.
  (* mv s0,a0 ; auipc a0 ; add a1 = fmt ; add a0,sp,504 ; mv a2,s2 ; mv a3,s3 ; mv a4,s4 ; mv a5,s1 ; mv a6,s0 ; jal dsl_note *)
  do 10 zstep. exact K.
Qed.

(** +0x124c: back from the note: snez s10,s0 ; j +0x18ac *)
Lemma u5_post : forall (Q : machine_state -> Prop) (rcz : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  -2^31 <= rcz < 2^31 ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 (if rcz =? 0 then 0 else 1)) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 rcz) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros RC K. unfold P_U5_RET_NOTE, P_U5_T18AC in *.
  (* snez s10,s0 *)
  zstep.
  replace (Z.b2z (0 <? Z.land rcz 18446744073709551615)) with (if rcz =? 0 then 0 else 1).
  - (* j +0x18ac *) zstep. exact K.
  - destruct (Z.eqb_spec rcz 0) as [->|NE]; [reflexivity|].
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    assert (0 < rcz mod 2 ^ 64).
    { destruct (Z.lt_ge_cases rcz 0).
      - rewrite <- (Z.mod_add rcz 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    destruct (Z.ltb_spec 0 (rcz mod 2 ^ 64)); [reflexivity| lia].
Qed.

(** +0x1d44: li s10,2 ; j +0x18ac *)
Lemma u5_skip : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_SKIP) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold P_U5_SKIP, P_U5_T18AC in *.
  zstep. zstep. exact K.
Qed.

(** +0x18ac: add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 (P_ACCT) *)
Lemma u5_t18ac : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> mem_inv psegs m -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U5_T18AC) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB MI PC K. unfold P_U5_T18AC, P_ACCT, P_VH_OFF, P_FNV_BASIS in *.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in PC. destruct PC as (PCC & PCA & PCB).
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** the accounting tail +0x2944 .. P_ARM_EXIT (the 11-15 P_tails, r2 UBSan: one entry, rc in s10, op in s5)       *)
(* ===================================================================== *)
(** what the tail writes in V: n_ok .. last_rc [V+88, V+120) and the digest [V+160, V+168) *)
Definition u5_tail_fp (SP : Z) : list (Z * Z) := [(SP + 504 + 88, SP + 504 + 120); (SP + 504 + 160, SP + 504 + 168)].

(** the digest as zstep leaves it (a land with the all-ones mask, the outer mod dropped by Z_to_bv) *)
Lemma u5_dg : forall d op rc, 0 <= d -> 0 <= op ->
  Z_to_bv 64 (Z.lxor (Z.land (Z.lxor d op * 1099511628211) 18446744073709551615) rc * 1099511628211) = Z_to_bv 64 (acct_digest d op rc).
Proof.
  intros d op rc Hd Hop. unfold acct_digest, P_FNV_PRIME. rewrite Z_to_bv_mod64'.
  assert (X : 0 <= Z.lxor d op) by (apply (proj2 (Z.lxor_nonneg d op)); split; intros; lia).
  change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma u5_tail : forall (Q : machine_state -> Prop) (SP : Z) (v : vmc) (k : pconst) (af rp op rc : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= op < 2^64 -> 0 <= rc <= 2 -> mem_inv psegs m -> vmc_wf v ->
  VAT psegs m (SP + 504) v -> PCONSTS m SP k af rp ->
  (forall (m' : word -> option byte) (y10 y11 y12 : word),
     VAT psegs m' (SP + 504) (acct_vmc v op rc) -> munch (u5_tail_fp SP) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 x13 x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ARM_EXIT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 op) x22 x23 x24 x25 (Z_to_bv 64 rc) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR RCR MI WF V PC K. unfold P_ACCT, P_ARM_EXIT, u5_tail_fp in *.
  pose proof (munch_refl [(SP + 504 + 88, SP + 504 + 120); (SP + 504 + 160, SP + 504 + 168)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_digest v WF) as R0. pose proof (wf_n_ok v WF) as R1. pose proof (wf_n_liberr v WF) as R2. pose proof (wf_n_skip v WF) as R3.
  unfold zu64 in R0, R1, R2, R3.
  unfold PCONSTS, const_cellsC, const_cells, const_cellsB, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF, P_FNV_PRIME in PC. destruct PC as (PCC & PCA & PCB).
  vat_open V.
  (* ld a0,664(sp) ; xor a1,a0,s5 ; li a0,1 ; ld a2,256(sp) ; mul ; xor s10 ; mul ; sw s10,620(sp) ; sd a1,664(sp) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite ?u5_dg by lia.
  (* beq s10,a0 ; bnez s10 *)
  zstep.
  destruct (Z.eq_dec rc 1) as [E1|N1].
  - subst rc. br_t B1. try clear B1.
    (* +0x2980: ld a1,600(sp) ; add ; sd ; sw a0,616(sp) ; j +0x29a0 *)
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [| exact MU| exact WM| exact MI].
    unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
  - br_f B1. try clear B1.
    zstep.
    destruct (Z.eq_dec rc 0) as [E0|N0].
    + subst rc. br_f B2. try clear B2.
      (* +0x2970: ld a0,592(sp) ; add ; sd ; j +0x29a0 *)
      zstep. zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
    + assert (E2 : rc = 2) by lia. subst rc. br_t B2. try clear B2.
      (* +0x2994: ld a0,608(sp) ; add ; sd *)
      zstep. zstep. zstep.
      eapply K; [| exact MU| exact WM| exact MI].
      unfold acct_vmc. cbn [Z.eqb Pos.eqb orb]. rewrite ?u5_dg in V by lia. vat_close. exact V.
Qed.
