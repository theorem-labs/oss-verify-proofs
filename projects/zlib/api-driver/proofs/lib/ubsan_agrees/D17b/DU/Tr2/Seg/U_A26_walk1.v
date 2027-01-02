(*                       ARM 26 (OP_CHECKSUM) of the r2 UBSAN pin (api         ,            ), machine pieces 1 (no checksum
   call):                 11-15                            (op26_s0 l.95-136, op26_s1 l.141-223, op26_agree l.452-493,
   op26_n2 l.498-514, op26_n3 l.519-537, op26_s7 l.542-559) with the r2 UBSan offsets, frame (D17b/DU/Tr2/PSpFrame: V at SPF+504,
   statics word at SPF+136, FNV basis at SPF+224) and register roles, read off              (symbol + offset):
     target_run+0x19bc a1 := sc_in (ld a1,8(s8)) ; beqz (SKIP, not taken) ; sd s5,144(sp) (op index) ;
              stage_bytes(V, sc_in, 0x2000, 1)                                                        (u26_s0)
     target_run+0x19d8 s1 := n ; TWO OUT-OF-LINE dsl_u8 calls (U_u8.dsl_u8_spec, built in w2) ; s0 := lo ;
              cut := (hi << 8 | lo) remuw (min(n,        ) + 1) -> s4                                  (u26_s1)
     target_run+0x1ba4 the agree word ; the first note's arguments                                    (u26_n1)
     target_run+0x1bf4 the second note's arguments                                                    (u26_n2)
     target_run+0x1c14 the third note's arguments ; s8 := statics (ld s8,136(sp))                     (u26_n3)
     target_run+0x1c40 s10 := 0 (rc) ; j +0x292c ; s11 := 1 ; s6 := sp+696 ; s7 := 255 ; s4 := 8 ;
              s3 := basis (ld 224(sp)) ; s5 := op (ld 144(sp)) ; to the accounting tail +0x2944 (P_ACCT) (u26_s7)
   The SKIP branch (sc_in = NULL, target_run+0x19c0 beqz -> +0x2178) is not walked: the caller has sc_in <> 0
   (ArmStmtP.scratch_ok: sc_in is a heap block's payload address), so u26_s0 takes 0 < D. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ===================================================================== *)
(** ** r2 UBSan code points of arm 26 (symbol + offset)                   *)
(* ===================================================================== *)
Definition U26_ENTRY : Z := (addr! (AddrU.f_target_run + 0x19bc)).      (** = P_ARM_ENTRY 26 *)
Definition U26_RET_STAGE : Z := (addr! (AddrU.f_target_run + 0x19d8)).  (** ra of the jal stage_bytes *)
Definition U26_CALLS : Z := (addr! (AddrU.f_target_run + 0x1a10)).      (** the first checksum call's `li a0,0` *)
Definition U26_AGREE : Z := (addr! (AddrU.f_target_run + 0x1ba4)).      (** after the twentieth call: ld a4,88(sp) *)
Definition U26_RET_N1 : Z := (addr! (AddrU.f_target_run + 0x1bf4)).     (** ra of the first jal dsl_note *)
Definition U26_RET_N2 : Z := (addr! (AddrU.f_target_run + 0x1c14)).     (** ra of the second *)
Definition U26_RET_N3 : Z := (addr! (AddrU.f_target_run + 0x1c40)).     (** ra of the third *)
Definition U26_NOTE : Z := AddrU.f_dsl_note.
Definition U26_STAGE : Z := AddrU.f_stage_bytes.

Lemma U26_ENTRY_arm : U26_ENTRY = P_ARM_ENTRY 26.
Proof. vm_compute. reflexivity. Qed.
Lemma U26_ACCT : P_ACCT = (addr! (AddrU.f_target_run + 0x2944)).
Proof. reflexivity. Qed.

(* ===================================================================== *)
(** ** pure helpers                                                       *)
(* ===================================================================== *)
Lemma set_pc_set_pcU26 : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.

(** two dsl_u8 reads = the u16 pair of the built H_u16 (RULING      the 11-15 lemma D17b/DU/Sp/A26_sim.v u16_two_u8, a
    pure lemma of a few lines, proved here under its own name; A26_sim is not built for r2) *)
Lemma u16_two_u8 : forall c P,
  u16_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P /\ u16_pc c P = u8_pc (set_pc c (u8_pc c)).
Proof.
  intros c P. unfold u16_val, u16_pc, u16_fun. rewrite !(u8_val_obyte _ P), !(u8_pc_obyte _ P). vmcbn.
  destruct (obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
  destruct (obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
Qed.

Lemma lor_shl8U26 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 -> Z.lor (Z.shiftl hi 8) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite Z.shiftl_mul_pow2 by lia. change (2^8) with 256.
  replace (hi * 256) with (hi * 2^8) by reflexivity. rewrite (lor_pow2 8 lo hi) by lia. lia.
Qed.
Lemma lor_shl8LU26 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.shiftl hi 8 mod 18446744073709551616) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. rewrite (Z.mod_small (Z.shiftl hi 8)); [apply lor_shl8U26; lia|].
  rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256. lia.
Qed.
Lemma lor_shl8MU26 : forall lo hi, 0 <= lo < 256 -> 0 <= hi < 256 ->
  Z.lor (Z.land (Z.shiftl hi 8) 18446744073709551615) lo = lo + 256 * hi.
Proof.
  intros lo hi Hlo Hhi. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply lor_shl8LU26; lia.
Qed.

(** a       for a first build: what the stepper left (the tag is a number) *)
Ltac u26_probe tag :=
  idtac "U26-PROBE"; idtac tag;
  lazymatch goal with |- evt _ _ (MS ?r _ ?pc _ _ _ _) => idtac r; idtac pc | |- ?G => idtac G end; fail 1.

(* ===================================================================== *)
(** ** target_run+0x19bc: sc_in ; the op index saved ; stage_bytes' arguments *)
(* ===================================================================== *)
Lemma u26_s0 : forall (Q : machine_state -> Prop) (SP D op : Z) (w0 : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 < D < 2^64 -> 0 <= op < 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 144) [C8 w0] -> rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
  (* at stage_bytes' entry, a0 = V, a1 = sc_in, a2 = 0x2000, a3 = 1 *)
  (forall (m' : word -> option byte),
     mem_inv psegs m' -> rw_cells psegs m' (SP + 144) [C8 (Z_to_bv 64 op)] ->
     rw_cells psegs m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 D)] ->
     munch [(SP + 144, SP + 152)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR (Z_to_bv 64 U26_RET_STAGE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                      (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 D) (Z_to_bv 64 8192) (Z_to_bv 64 1) x14 x15 x16 x17
                      x18 x19 x20 (Z_to_bv 64 op) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U26_STAGE) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 (Z_to_bv 64 op) x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB DR OPR MI OPC SC KC.
  unfold U26_ENTRY, U26_RET_STAGE, U26_STAGE, PDSL_STATICS in *.
  let t := eval vm_compute in (AddrU.d_dsl_alloc_armed + 8) in change (AddrU.d_dsl_alloc_armed + 8) with t in *.
  pose proof (munch_refl [(SP + 144, SP + 152)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* ld a1,8(s8) ; beqz a1 *)
  zstep. zstep.
  br_f B. clear B.
  (* sd s5,144(sp) ; add a0,sp,504 ; lui a2,0x2 ; li a3,1 ; jal stage_bytes *)
  zstep. zstep. zstep. zstep. zstep.
  eapply KC; [eassumption| eassumption| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** target_run+0x19d8: n ; two dsl_u8 calls ; the cut                  *)
(* ===================================================================== *)
Lemma u26_s1 : forall (Q : machine_state -> Prop) (SP n : Z) (v : vmc) (P : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= n <= 8192 ->
  VAT psegs m (SP + 504) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 504) v P ->
  (forall (m' : word -> option byte) (z1 z10 z11 z12 z13 : word),
     VAT psegs m' (SP + 504) (set_pc v (u16_pc v P)) -> u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' ->
     munch [(SP + 504 + 16, SP + 504 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR z1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 (u8_val v P)) (Z_to_bv 64 n) z10 z11 z12 z13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 (u16_val v P mod (n + 1))) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 U26_CALLS) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_RET_STAGE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB NR V PB MI PRE K.
  unfold U26_RET_STAGE, U26_CALLS in *.
  pose proof (u8_pre_next _ _ _ PRE) as PRE1.
  pose proof (u8_val_range v P) as RLO.
  pose proof (u8_val_range (set_pc v (u8_pc v)) P) as RHI.
  pose proof (munch_refl [(SP + 504 + 16, SP + 504 + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  call (dsl_u8_spec (SP + 504) v P); [exact V| exact PB| exact MI| exact PRE|].
  clear V. rename PC into V. try clear PB. rename POST into PB. rename MI0 into MI.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep.
  call (dsl_u8_spec (SP + 504) (set_pc v (u8_pc v)) P); [exact V| exact PB| exact MI| exact PRE1|].
  clear V. rename PC into V. try clear PB. rename POST into PB. rename MI0 into MI.
  rewrite set_pc_set_pcU26 in V.
  (* lui a2,0x10 ; mv a1,s1 ; bltu s1,a2 (taken) *)
  zstep. zstep. zstep. br_t B. clear B.
  (* sll a0,a0,8 ; or a0,a0,s0 ; add a1,a1,1 ; remuw s4,a0,a1 *)
  zstep. zstep.
  first [ rewrite (lor_shl8LU26 (u8_val v P) (u8_val (set_pc v (u8_pc v)) P)) by lia
        | rewrite (lor_shl8MU26 (u8_val v P) (u8_val (set_pc v (u8_pc v)) P)) by lia
        | rewrite (lor_shl8U26 (u8_val v P) (u8_val (set_pc v (u8_pc v)) P)) by lia
        | rewrite (shl_mod64_small (u8_val (set_pc v (u8_pc v)) P) 8) by lia;
          rewrite (lor_pow2 8 (u8_val v P) (u8_val (set_pc v (u8_pc v)) P)) by lia
        | u26_probe 1 ].
  zstep. zstep.
  first [ rewrite (v_remuw_small (u8_val v P + 256 * u8_val (set_pc v (u8_pc v)) P) (n + 1)) by lia
        | rewrite (v_remuw_small (u8_val v P + u8_val (set_pc v (u8_pc v)) P * 2^8) (n + 1)) by lia
        | u26_probe 2 ].
  destruct (u16_two_u8 v P) as [EV EP].
  replace (mv_prog (set_pc v (u8_pc v))) with (mv_prog v) in PB by (destruct v; reflexivity).
  rewrite <- EV.
  eapply K; [| exact PB| exact MI| exact MU| exact WM].
  rewrite EP. exact V.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1ba4: the agree word ; the first note's arguments     *)
(* ===================================================================== *)
(** the word identity in THIS image's grouping: ((((a^az | c^cz) | a^ac) | c^cc) | c^cg), with az = a and cz = c *)
Lemma agree_wordU26 : forall a c ac cc cg : Z, 0 <= a -> 0 <= c -> 0 <= ac -> 0 <= cc -> 0 <= cg ->
  (Z.lor (Z.lor (Z.lor (Z.lor (Z.lxor a a) (Z.lxor c c)) (Z.lxor a ac)) (Z.lxor c cc)) (Z.lxor c cg) <? 1)
  = ((a =? ac) && (c =? cc) && (c =? cg))%bool.
Proof.
  intros a c ac cc cg Ha Hc Hac Hcc Hcg.
  set (x := Z.lor _ _).
  assert (NN : 0 <= x) by (subst x; repeat (apply Z.lor_nonneg; split); apply Z.lxor_nonneg; lia).
  assert (IFF : x = 0 <-> (a = ac /\ c = cc /\ c = cg)).
  { subst x. replace (Z.lxor a a) with 0 by (symmetry; apply Z.lxor_nilpotent).
    replace (Z.lxor c c) with 0 by (symmetry; apply Z.lxor_nilpotent).
    rewrite !Z.lor_0_l. rewrite !Z.lor_eq_0_iff, !Z.lxor_eq_0_iff. tauto. }
  destruct (Z.eqb_spec a ac) as [E1|N1]; destruct (Z.eqb_spec c cc) as [E2|N2]; destruct (Z.eqb_spec c cg) as [E3|N3]; cbn [andb].
  1: { apply Z.ltb_lt. enough (x = 0) by lia. apply IFF. tauto. }
  all: apply Z.ltb_ge; enough (x <> 0) by lia; intros E; apply IFF in E; tauto.
Qed.

(** registers at +0x1ba4 (after the twentieth call): s0 = c (crc32's), s1 = n, s2 = c1, s3 = a2, s4 = cut, s5 = gen,
    s6 = c2, s7 = cc, s8 = cg, s10 = ac; the frame words 64 .. 88(sp): a1, c (crc32_z's), a (adler32_z's), a (adler32's) *)
Lemma u26_n1 : forall (Q : machine_state -> Prop) (SP n cut a c a1 a2 c1 c2 ac vcc vgen vcg : Z)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  0 <= a < 2^32 -> 0 <= c < 2^32 -> 0 <= ac < 2^32 -> 0 <= vcc < 2^64 -> 0 <= vcg < 2^64 ->
  rw_cells psegs m (SP + 64) [C8 (Z_to_bv 64 a1); C8 (Z_to_bv 64 c); C8 (Z_to_bv 64 a); C8 (Z_to_bv 64 a)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U26_RET_N1) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 c) (Z_to_bv 64 a)
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 AddrU.a_target_run_47) (Z_to_bv 64 n) (Z_to_bv 64 cut) (Z_to_bv 64 a) (Z_to_bv 64 c)
                   (Z_to_bv 64 (Z.b2z ((a =? ac) && (c =? vcc) && (c =? vcg))%bool)) x17
                   (Z_to_bv 64 c1) (Z_to_bv 64 a2) (Z_to_bv 64 cut) (Z_to_bv 64 vgen) (Z_to_bv 64 c2) (Z_to_bv 64 vcc)
                   (Z_to_bv 64 vcg) x25 (Z_to_bv 64 ac) (Z_to_bv 64 c) x28 x29 x30 x31)
        F (Z_to_bv 64 U26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 c) (Z_to_bv 64 n) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 c1) (Z_to_bv 64 a2) (Z_to_bv 64 cut) (Z_to_bv 64 vgen) (Z_to_bv 64 c2) (Z_to_bv 64 vcc)
                   (Z_to_bv 64 vcg) x25 (Z_to_bv 64 ac) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_AGREE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB Ra Rc Rac Rcc Rcg FR K.
  unfold U26_AGREE, U26_RET_N1, U26_NOTE in *.
  (* ld a4,88(sp) ; mv a2,s1 ; ld s1,80(sp) ; xor a0,a4,s1 ; ld s11,72(sp) ; xor a1,s0,s11 ; or a0,a0,a1 ; xor a1,a4,s10 ;
     or a0,a0,a1 ; xor a1,s0,s7 ; or a0,a0,a1 ; xor a1,s0,s8 ; or a0,a0,a1 ; seqz a6,a0 *)
  do 14 zstep.
  first [ rewrite (agree_wordU26 a c ac vcc vcg) by lia | u26_probe 3 ].
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a3,s4 ; mv a5,s0 ; jal dsl_note *)
  do 6 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1bf4: the second note's arguments                     *)
(* ===================================================================== *)
Lemma u26_n2 : forall (Q : machine_state -> Prop) (SP a1 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  rw_cells psegs m (SP + 64) [C8 (Z_to_bv 64 a1)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U26_RET_N2) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 AddrU.a_target_run_48) x9 (Z_to_bv 64 a1) x19 x26 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_RET_N1) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB FR K.
  unfold U26_RET_N1, U26_RET_N2, U26_NOTE in *.
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s1 ; ld a3,64(sp) ; mv a4,s3 ; mv a5,s10 ; jal dsl_note *)
  do 8 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1c14: the third note's arguments ; s8 back from band A *)
(* ===================================================================== *)
Lemma u26_n3 : forall (Q : machine_state -> Prop) (SP : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> PCONSTS m SP k af rp ->
  evt psegs Q (MS (mkR (Z_to_bv 64 U26_RET_N3) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9
                   (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 AddrU.a_target_run_49) x27 x18 x22 x23 x21 x24
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_RET_N2) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PC K.
  unfold U26_RET_N2, U26_RET_N3, U26_NOTE in *.
  unfold PCONSTS, const_cells, P_BAND_OFF, PDSL_STATICS in PC. unfold PDSL_STATICS in K.
  destruct PC as (PCc & PCa & PCb).
  (* auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s11 ; mv a3,s2 ; mv a4,s6 ; mv a5,s7 ; mv a6,s5 ; mv a7,s8 ;
     ld s8,136(sp) ; jal dsl_note *)
  do 11 zstep. exact K.
Qed.

(* ===================================================================== *)
(** ** target_run+0x1c40: rc 0 ; the restores ; to the accounting tail    *)
(* ===================================================================== *)
Lemma u26_s7 : forall (Q : machine_state -> Prop) (SP op : Z) (k : pconst) (af rp : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= op < 2^64 ->
  PCONSTS m SP k af rp -> rw_cells psegs m (SP + 144) [C8 (Z_to_bv 64 op)] ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 op) (Z_to_bv 64 (SP + P_VH_OFF)) (Z_to_bv 64 255) x24 x25
                   (Z_to_bv 64 0) (Z_to_bv 64 1) x28 x29 x30 x31)
        F (Z_to_bv 64 P_ACCT) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_RET_N3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB OPR PC OPC K.
  unfold U26_RET_N3, P_ACCT, P_VH_OFF in *.
  unfold PCONSTS, const_cellsB, P_BANDB_OFF, P_FNV_BASIS in PC. unfold P_FNV_BASIS in K.
  destruct PC as (PCc & PCa & PCb).
  (* li s10,0 ; j +0x292c ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; ld s5,144(sp) *)
  do 8 zstep. exact K.
Qed.

(** the same entry, stopping at the shared reload block target_run+0x292c (the accounting tail's og_t292c, row P_H1_ACCT:
    RULING R3.5, the restores are the tail site's, not walked here) *)
Definition U26_T292C : Z := (addr! (AddrU.f_target_run + 0x292c)).
Lemma u26_s7a : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_T292C) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U26_RET_N3) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unfold U26_RET_N3, U26_T292C in *.
  (* li s10,0 ; j +0x292c *)
  do 2 zstep. exact K.
Qed.
