(*                        (api r2          UBSAN, pin                     , lps         ): segment U_A04 = ARM 4 (def_params)
   of target_run on the r2 UBSan pin, the proof of                's U_A04_stmt (D17b/DU/Tr2/Seg/U_A04). Route (       ,
   UBSan section): dsl_step is inlined in the r2 UBSan target_run, so the walk has the PLAIN shape;                 11-15
   plain proof (w2 plain-tactic sources D17b/DP/Sp/P_dparams.v, edition t15, and P_dparams_head.v) with the r2 UBSan values,
   the UBSan callees of the 11-15 UBSan arm 4 (D17b/DU/Sp/A4_head.v: dsl_u8 and dsl_hset CALLED), and the shared r2 sites
   (        R3, R5, R7,    ,    ,    ) in place of the 11-15 closure over the concrete librepP.
   PART 1: the machine pieces u4_s0 .. u4_s11 (target_run+0x780 .. +0x92c, +0x18a8 .. +0x18bc), from my built
   U_A04_head.v, inlined here so the file needs only       
   PART 2: the small pure facts below are restated under their 11-15 names (RULING    ) from          's built
   src/U_A07_proof.v (its     block, each with its 11-15 source), word for word.
   PART 3: the arm: Section ArmU4, Hypotheses = the 11-15 Section Arm4O's carried to r2 (listed in the INDEX line).
   Template of the site calls:          's U_A07_core (the same DU sites).
   The TAIL of U_A04_core after the deflatePending post (u4_s8 .. u4_s11: note, report, note_msg, the accounting post) and
   its helper lemmas before Section ArmU4 were written by           (session         ; the     's assignment       ) and
   integrated here by me. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader DeflateGz.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU ZdNoGuardU ZdRdiBlkDefU ZdHdrpApiU.   (* the guard-is-false laws; used_set (image free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres USpVm U_u8.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD SpinePure BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD ArmKitP ZArmsGen BlkLift BudLift.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.   (* dsl_choice_run (image free) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require BlkDef.   (* dblk (image free), qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudKeepC BlkKeepC BlkSite.   (* PSd; WK; want_def_site_blk_pre (image free, built) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.   (*       's DU frame library, built in       *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require P_fr_lib.   (*       's DU P_fr_lib (   ): bound-parametric frame lemmas, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import ArmBud_r2 ArmBudP_r2 want_def_site_stmtO_r2 hset_siteA_r2
     deflateParams_siteO_r2 deflatePending_siteO_r2 note_siteG_r2 report_siteGP_r2 note_msg_siteO_r2 minvc_reframe_r2
     minvc_reframe_h_r2 acct_tailK_r2 acct_post_r2 LibRepCurDef_r2 LibRepDef2_r2 LibRepBud_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase U_A04.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MEM := (word -> option byte).

Definition P_U4_ENTRY : Z := (addr! (AddrU.f_target_run + 0x780)).        (** = P_ARM_ENTRY 4 *)
Definition P_U4_RET_WD : Z := (addr! (AddrU.f_target_run + 0x790)).       (** ra of the jal want_def *)
Definition P_U4_RET_U8A : Z := (addr! (AddrU.f_target_run + 0x79c)).      (** ra of the 1st jal dsl_u8 (level byte) *)
Definition P_U4_RET_U8B : Z := (addr! (AddrU.f_target_run + 0x7a8)).      (** ra of the 2nd jal dsl_u8 (strategy byte) *)
Definition P_U4_RET_HSET : Z := (addr! (AddrU.f_target_run + 0x7e8)).     (** ra of the jal dsl_hset *)
Definition P_U4_RET_U8C : Z := (addr! (AddrU.f_target_run + 0x868)).      (** ra of the 3rd jal dsl_u8 (u16 low byte) *)
Definition P_U4_RET_U8D : Z := (addr! (AddrU.f_target_run + 0x874)).      (** ra of the 4th jal dsl_u8 (u16 high byte) *)
Definition P_U4_RET_PARAMS : Z := (addr! (AddrU.f_target_run + 0x8b8)).   (** ra of the jal deflateParams *)
Definition P_U4_RET_PEND : Z := (addr! (AddrU.f_target_run + 0x8cc)).     (** ra of the jal deflatePending *)
Definition P_U4_RET_NOTE : Z := (addr! (AddrU.f_target_run + 0x8f0)).     (** ra of the jal dsl_note *)
Definition P_U4_MSG : Z := (addr! (AddrU.f_target_run + 0x914)).          (** the note_msg call = ra of the jal dsl_report *)
Definition P_U4_RET_MSG : Z := (addr! (AddrU.f_target_run + 0x920)).      (** ra of the jal note_msg *)
Definition P_U4_WANT_DEF : Z := AddrU.f_want_def.
Definition P_U4_U8 : Z := AddrU.f_dsl_u8.
Definition P_U4_HSET : Z := AddrU.f_dsl_hset.
Definition P_U4_PARAMSF : Z := AddrU.f_deflateParams.
Definition P_U4_PENDING : Z := AddrU.f_deflatePending.
Definition P_U4_NOTE : Z := AddrU.f_dsl_note.
Definition P_U4_REPORT : Z := AddrU.f_dsl_report.
Definition P_U4_NOTE_MSG : Z := AddrU.f_note_msg.
Definition P_U4_FMT : Z := AddrU.a_target_run_19.   (** "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n" *)
Definition P_U4_OUT : Z := AddrU.a_target_run_20.   (** "  out" *)

Lemma P_U4_ENTRY_arm : P_U4_ENTRY = P_ARM_ENTRY 4.
Proof. vm_compute. reflexivity. Qed.

(* ===================================================================== *)
(** ** small image-free facts (the 11-15 P_dparams_head's, restated)      *)
(* ===================================================================== *)

(** brute-force check of an identity on [i, i + k) (11-15 P_dparams_head.checkFrom4 / checkFrom4_sound) *)
Fixpoint checkFrom4 (k : nat) (i : Z) (f : Z -> bool) : bool := match k with O => true | S k' => f i && checkFrom4 k' (i + 1) f end.
Lemma checkFrom4_sound : forall k i f, checkFrom4 k i f = true -> forall b, i <= b < i + Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros i f H b Hb; [lia|]. cbn [checkFrom4] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b i) as [->|NE]; [exact H1|]. apply (IH (i + 1) f H2). lia.
Qed.
(** the same on [0, k) with a Z bound *)
Definition checkZ4 (k : Z) (f : Z -> bool) : bool := checkFrom4 (Z.to_nat k) 0 f.
Lemma checkZ4_sound : forall k f, checkZ4 k f = true -> forall b, 0 <= b < k -> f b = true.
Proof. intros k f H b Hb. apply (checkFrom4_sound (Z.to_nat k) 0 f H). rewrite Z2Nat.id by lia. lia. Qed.

(** a goal [l = r] over Z, both functions of [x] with [0 <= x < k] in context, by enumeration (the 11-15 byte_fun_eq4,
    generalised to any bound) *)
Ltac enum_eq4 x k :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern x in l) in let R := (eval pattern x in r) in
    lazymatch L with ?gl _ => lazymatch R with ?gr _ =>
      let E := fresh "EB" in
      pose proof (checkZ4_sound k (fun y => Z.eqb (gl y) (gr y)) ltac:(vm_compute; reflexivity) x ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.
(** the same for two words [Z_to_bv 64 _ = Z_to_bv 64 _] (any word terms): compare the unsigned values *)
Ltac enum_bv4 x k := apply bv_eq; enum_eq4 x k.

(** two variables: [0 <= x < kx], [0 <= y < ky] *)
Lemma checkZ2_sound : forall kx ky (f : Z -> Z -> bool), checkZ4 kx (fun x => checkZ4 ky (fun y => f x y)) = true ->
  forall x y, 0 <= x < kx -> 0 <= y < ky -> f x y = true.
Proof.
  intros kx ky f H x y Hx Hy. apply (checkZ4_sound ky (fun y => f x y)); [| exact Hy]. exact (checkZ4_sound kx _ H x Hx).
Qed.
Ltac enum2_eq4 x y kx ky :=
  match goal with |- ?l = ?r =>
    let L := (eval pattern x, y in l) in let R := (eval pattern x, y in r) in
    lazymatch L with ?gl _ _ => lazymatch R with ?gr _ _ =>
      let E := fresh "EB" in
      pose proof (checkZ2_sound kx ky (fun a b => Z.eqb (gl a b) (gr a b)) ltac:(vm_compute; reflexivity) x y ltac:(lia) ltac:(lia)) as E;
      cbv beta in E; apply Z.eqb_eq in E; exact E
    end end
  end.
Ltac enum2_bv4 x y kx ky := apply bv_eq; enum2_eq4 x y kx ky.

(** the machine's u16: (hi << 8) | lo (11-15 P_dparams_head.lor_u16_4) *)
Lemma lor_u16_4 : forall b0 b1, 0 <= b0 < 256 -> Z.lor (256 * b1) b0 = b0 + 256 * b1.
Proof.
  intros b0 b1 H0.
  assert (L : Z.land (256 * b1) b0 = 0).
  { replace b0 with (Z.land (Z.ones 8) b0) at 1 by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; cbn; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. replace (256 * b1) with (b1 * 2^8) by (cbn; lia).
    rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact L. rewrite <- Z.add_nocarry_lxor by exact L. lia.
Qed.

(** clang's inlined dsl_bounded(V, 16384) on the u16 (lui ; addw -3 ; mul ; srlw 30 ; srl 30 ; sll 14 ; or ; subw ; zext16), in
    the exact form the walk leaves: q = (x * 65533) >> 30 = x / 16385 <= 3, so (q << 14) | q = 16385 q. A pure lemma (   ),
    restated from          's src/U_A02_proof.v (mod16385_clang, bv_wrap32_smallU; the same clang sequence in arm 2), with
    lor_u16_4 for its lor_bytes. *)
Lemma bv_wrap32_smallU : forall z, 0 <= z < 2^32 -> bv_wrap 32 z = z.
Proof.
  intros z H. unfold bv_wrap. replace (bv_modulus 32) with (2^32) by reflexivity. apply Z.mod_small; exact H.
Qed.
Lemma mod16385_clang : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  (bv_swrap 32
     (Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a -
      Z.lor (Z.shiftl (Z.shiftr ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                   mod 18446744073709551616) 30) 14 mod 18446744073709551616)
            (bv_swrap 32 (Z.shiftr (bv_wrap 32 ((Z.lor (bv_swrap 32 (Z.shiftl b 8) mod 18446744073709551616) a * 65533)
                                                  mod 18446744073709551616)) 30) mod 18446744073709551616))
     mod 18446744073709551616) mod 65536
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb.
  pose proof (byte_cases (fun c => Z.eqb (bv_swrap 32 (Z.shiftl c 8) mod 18446744073709551616) (256 * c))
                ltac:(vm_compute; reflexivity) b Hb) as E1.
  cbv beta in E1. apply Z.eqb_eq in E1. rewrite E1. clear E1.
  rewrite (lor_u16_4 a b) by lia.
  set (X := a + 256 * b). assert (XR : 0 <= X < 65536) by (subst X; lia). clearbody X.
  rewrite (Z.mod_small (X * 65533) 18446744073709551616) by lia.
  rewrite (bv_wrap32_smallU (X * 65533)) by lia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 30) with 1073741824.
  assert (Q : (X * 65533) / 1073741824 = X / 16385 /\ 0 <= X / 16385 <= 3).
  { pose proof (Z.div_mod (X * 65533) 1073741824 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (X * 65533) 1073741824 ltac:(lia)) as M1.
    pose proof (Z.div_mod X 16385 ltac:(lia)) as D2.
    pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
    set (q1 := (X * 65533) / 1073741824) in *. set (r1 := (X * 65533) mod 1073741824) in *.
    set (q2 := X / 16385) in *. set (r2 := X mod 16385) in *.
    clearbody q1 r1 q2 r2. lia. }
  destruct Q as [Q QR]. rewrite Q.
  set (q := X / 16385) in *.
  rewrite (swrap32_id q) by lia. rewrite (Z.mod_small q 18446744073709551616) by lia.
  rewrite (Z.shiftl_mul_pow2 q 14) by lia. rewrite (Z.mod_small (q * 2 ^ 14) 18446744073709551616) by lia.
  rewrite (lor_pow2 14 q q) by lia.
  pose proof (Z.div_mod X 16385 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound X 16385 ltac:(lia)) as M2.
  fold q in D2. change (2 ^ 14) with 16384 in *.
  rewrite (swrap32_id (X - (q + q * 16384))) by lia.
  rewrite (Z.mod_small (X - (q + q * 16384)) 18446744073709551616) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.

(** the same identity in the form arm 4's walk leaves in s4 (the stepper's masks: Z.land _ (2^64 - 1) for each mod 2^64, and
    Z.land _ 65535 for the zext16 of [sll 48 ; srl 48]) *)
Lemma mod16385_clang4 : forall a b, 0 <= a < 256 -> 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a -
     Z.lor (Z.land (Z.shiftl (Z.shiftr (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                               18446744073709551615) 30) 14) 18446744073709551615)
           (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.land (Z.lor (Z.land (bv_swrap 32 (Z.shiftl b 8)) 18446744073709551615) a * 65533)
                                                              18446744073709551615)) 30)) 18446744073709551615)))
     18446744073709551615) 65535
  = (a + 256 * b) mod 16385.
Proof.
  intros a b Ha Hb. rewrite <- (mod16385_clang a b Ha Hb).
  change 18446744073709551615 with (Z.ones 64). change 65535 with (Z.ones 16).
  rewrite !Z.land_ones by lia. reflexivity.
Qed.

(** [snez] of a signed int (11-15 P_dparams_head.snez_mod4 / snez_land4) *)
Lemma snez_mod4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? rcv mod 18446744073709551616) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551616 with (2 ^ 64).
  destruct (Z.eqb_spec rcv 0) as [->|NE]; [reflexivity|].
  assert (0 < rcv mod 2 ^ 64).
  { destruct (Z.lt_ge_cases rcv 0).
    - rewrite <- (Z.mod_add rcv 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  replace (0 <? rcv mod 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
Lemma snez_land4 : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.b2z (0 <? Z.land rcv 18446744073709551615) = (if rcv =? 0 then 0 else 1).
Proof.
  intros rcv R. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. exact (snez_mod4 rcv R).
Qed.

(* ===================================================================== *)
(** ** the pieces                                                          *)
(* ===================================================================== *)

(** +0x780: hn := 0 (the line band's word at SP + 264) ; want_def(V, &hn)  (11-15 dp_s0) *)
Lemma u4_s0 : forall (Q : machine_state -> Prop) (SP : Z) (w0 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> mem_inv psegs m -> rw_cells psegs m (SP + 264) [C8 w0] ->
  (forall m', munch [(SP + 264, SP + 272)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SP + 264) [C8 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_WD) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 (SP + 264)) x12 x13 x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_WANT_DEF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 MI FR K. unfold P_U4_ENTRY, P_U4_WANT_DEF, P_U4_RET_WD in *.
  pose proof (munch_refl [(SP + 264, SP + 272)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,264(sp) ; add a0,sp,504 ; add a1,sp,264 ; jal want_def *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (SP + 264) _ |- _ => rename H into FR1 end | idtac "noFR"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.
  eapply K; [exact MU1| exact WM1| exact MI1| exact FR1].
Qed.

(** +0x790: back from want_def (a0 = the stream word): s0 := it ; dsl_u8(V) (the level byte) *)
Lemma u4_s1 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8A) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x10 x9 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_WD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_WD, P_U4_RET_U8A, P_U4_U8 in *.
  (* mv s0,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x79c: back from dsl_u8 (a0 = the level byte): s1 := it ; dsl_u8(V) (the strategy byte) *)
Lemma u4_s2 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8B) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8A) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_U8A, P_U4_RET_U8B, P_U4_U8 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x7a8: pend := 0 ; bits := 0 (the locals at SP + 1152 / SP + 1204) ; s10 := 2 ; s == NULL or sc_out == NULL -> the
    shared tail | dsl_hset(V, K_DEF, s, s, hn | DEF_USED)  (11-15 dp_s2, the scan now a call) *)
Lemma u4_s3 : forall (Q : machine_state -> Prop) (SP pv sout hnv : Z) (j1 j2 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 <= pv < 2^64 -> 0 <= sout < 2^64 -> 0 <= hnv < 2^64 ->
  mem_inv psegs m -> rw_cells psegs m (SP + 1152) [C4 j1] -> rw_cells psegs m (SP + 1204) [C4 j2] ->
  rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] -> rw_cells psegs m (SP + 264) [C8 (Z_to_bv 64 hnv)] ->
  (* s = NULL or sc_out = NULL: the shared tail with s10 = 2 (DSL_SKIP) *)
  (forall m' (z10 z18 : word), pv = 0 \/ sout = 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 z10 x11 x12 x13 x14 x15 x16 x17
                      z18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  (* both there: the dsl_hset call *)
  (forall m', pv <> 0 -> sout <> 0 -> munch [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (SP + 1152) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (SP + 1204) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_HSET) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 3)
                      (Z_to_bv 64 pv) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.lor hnv 256)) x15 x16 x17
                      x10 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 (Z_to_bv 64 2) x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_HSET) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8B) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PVR SOR HNR MI F1 F2 SO HN KS KC.
  unfold P_U4_RET_U8B, P_U4_RET_HSET, P_U4_HSET, P_ACCT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(SP + 1152, SP + 1156); (SP + 1204, SP + 1208)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sw zero,1152(sp) ; sw zero,1204(sp) ; li s10,2 ; bnez s0 *)
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec pv 0) as [PZ|PNZ].
  - subst pv. br_f B0. try clear B0. (* j +0x2944 *) zstep.
    eapply (KS _ _ _); [left; reflexivity| exact MU| exact WM| | |]; assumption.
  - br_t B0. try clear B0.
    (* mv s2,a0 ; ld a0,16(s8) ; bnez a0 *)
    zstep. zstep. zstep.
    destruct (Z.eq_dec sout 0) as [SZ|SNZ].
    + subst sout. br_f B1. try clear B1. (* j +0x2944 *) zstep.
      eapply (KS _ _ _); [right; reflexivity| exact MU| exact WM| | |]; assumption.
    + br_t B1. try clear B1.
      (* ld a0,264(sp) ; or a4,a0,256 ; add a0,sp,504 ; li a1,3 ; mv a2,s0 ; mv a3,s0 ; jal dsl_hset *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (KC _); [exact PNZ| exact SNZ| exact MU| exact WM| | |]; assumption.
Qed.

(** +0x7e8: back from dsl_hset: the UBSan alignment check of s (8-aligned: not taken) ; level = b0 % 11 - 1 into s3 ;
    strategy = b1 % 5 into s2 ; next_in := 0 ; avail_in := 0 ; s8 := band A's statics cell ; next_out := sc_out ;
    dsl_u8(V) (the u16's low byte)  (11-15 dp_s3a with the operand arithmetic of dp_s1) *)
Lemma u4_s4 : forall (Q : machine_state -> Prop) (SP pv sout b0 b1 : Z) (w0 w8 w24 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> 0 < pv -> pv mod 8 = 0 -> pv + 112 <= SP -> 0 <= sout < 2^64 ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->   (* the stream is outside the image (11-15 DU A4_head.a4_s4's premise) *)
  0 <= b0 < 256 -> 0 <= b1 < 256 -> mem_inv psegs m ->
  rw_cells psegs m pv [C8 w0] -> rw_cells psegs m (pv + 8) [C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24] ->
  rw_cells psegs m (SP + 136) [C8 (Z_to_bv 64 PDSL_STATICS)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (forall m' (z9 z11 z12 w18 w19 : word), w19 = Z_to_bv 64 (b0 mod 11 - 1) -> w18 = Z_to_bv 64 (b1 mod 5) ->
     munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' pv [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 8) [C4 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 sout)] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8C) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) z9 (Z_to_bv 64 (SP + 504)) z11 z12 x13 x14 x15 x16 x17
                      w18 w19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_U8) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 b0) x10 x11 x12 x13 x14 x15 x16 x17
                   (Z_to_bv 64 b1) x19 x20 x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_HSET) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 PV0 PV8 PVS SOR PVI B0R B1R MI C0 C8 C24 C136 SO K.
  unfold P_U4_RET_HSET, P_U4_RET_U8C, P_U4_U8, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  pose proof (munch_refl [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* and a0,s0,7 ; beqz a0 (taken: s is 8-aligned) *)
  zstep. rewrite (land7_mod8 pv) by lia. zstep. br_t K0. try clear K0.
  (* the operand arithmetic, the three stream stores, ld s8,136(sp), ld a1,16(s8) ; zext.b s2 ; subw s1 ; zext.b s3 ;
     add s3,-1 ; sd a1,24(s0) ; add a0,sp,504 ; jal dsl_u8 *)
  do 8 zstep. do 7 zstep. do 5 zstep. do 5 zstep. do 4 zstep.   (*       p2 had do 14 zstep at 2.02 s u *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx pv _ |- _ => rename H into C0' end | idtac "noC0"];
    first [lazymatch goal with H : rw_cells psegs mx (pv + 8) _ |- _ => rename H into C8' end | idtac "noC8"];
    first [lazymatch goal with H : rw_cells psegs mx (pv + 24) _ |- _ => rename H into C24' end | idtac "noC24"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"]
  end.
  eapply K; [| | exact MU'| exact WM'| exact MI'| exact C0'| exact C8'| exact C24'].
  - enum_bv4 b0 256.
  - enum_bv4 b1 256.
Qed.

(** +0x868: back from dsl_u8 (a0 = the u16's low byte): s1 := it ; dsl_u8(V) (the high byte) *)
Lemma u4_s5 : forall (Q : machine_state -> Prop) (SP : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_U8D) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x10 (Z_to_bv 64 (SP + 504)) x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_U8) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8C) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_U8C, P_U4_RET_U8D, P_U4_U8 in *.
  (* mv s1,a0 ; add a0,sp,504 ; jal dsl_u8 *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x874: back from dsl_u8 (a0 = the high byte, s1 = the low byte): u = lo + 256 hi ; oc = u mod 16385 into s4
    (the inlined dsl_bounded(V, 16384)) ; avail_out := oc ; deflateParams(s, level, strategy)  (11-15 dp_s3b's tail + dp_s3c) *)
Lemma u4_s6 : forall (Q : machine_state -> Prop) (pv c0 c1 : Z) (lvw stw w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < pv -> pv + 112 <= 2^64 -> 0 <= c0 < 256 -> 0 <= c1 < 256 -> mem_inv psegs m -> rw_cells psegs m (pv + 32) [C4 w32] ->
  (forall m' (w20 : word), w20 = Z_to_bv 64 ((c0 + 256 * c1) mod 16385) ->
     munch [(pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (pv + 32) [C4 w20] ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_PARAMS) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 pv) lvw stw x13 x14 x15 x16 x17
                      stw lvw w20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_PARAMSF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 c0) (Z_to_bv 64 c1) x11 x12 x13 x14 x15 x16 x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_U8D) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros PV0 PVH C0R C1R MI C32 K. unfold P_U4_RET_U8D, P_U4_RET_PARAMS, P_U4_PARAMSF in *.
  pose proof (munch_refl [(pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sllw a0,a0,8 ; lui a1,0x10 ; or a0,a0,s1 ; addw a1,a1,-3 ; mul ; srlw ; srl ; sll ; or ; subw ; sll 48 ; srl s4 48 *)
  do 12 zstep.
  (* s4 is (lo + 256 hi) mod 16385: mod16385_clang (symbolic); the 65536-pair enumeration only if its form does not match *)
  first [ rewrite (mod16385_clang4 c0 c1) by lia
        | idtac "u4_s6: mod16385_clang4 did not match" ].
  (* sw s4,32(s0) ; mv a0,s0 ; mv a1,s3 ; mv a2,s2 ; jal deflateParams *)
  do 5 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : rw_cells psegs mx (pv + 32) _ |- _ => rename H into C32' end | idtac "noC32"];
    first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"]
  end.
  eapply K; [| exact MU'| exact WM'| exact MI'| exact C32'].
  first [ reflexivity | enum2_bv4 c0 c1 256 256 ].
Qed.

(** +0x8b8: back from deflateParams (a0 = rc): s1 := rc ; deflatePending(s, &pend, &bits)  (11-15 dp_s4) *)
Lemma u4_s7 : forall (Q : machine_state -> Prop) (SP pv : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_PEND) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 pv)
                   (Z_to_bv 64 (SP + 1152)) (Z_to_bv 64 (SP + 1204)) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_PENDING) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 rcw x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_PARAMS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_RET_PARAMS, P_U4_RET_PEND, P_U4_PENDING in *.
  (* mv s1,a0 ; add a1,sp,1152 ; add a2,sp,1204 ; mv a0,s0 ; jal deflatePending *)
  do 5 zstep. exact K.
Qed.

(** +0x8cc: back from deflatePending: a5 := pend ; a6 := bits (32-bit loads from the locals) ; the note's arguments ;
    jal dsl_note (six register arguments, no stack word)  (11-15 dp_s5) *)
Lemma u4_s8 : forall (Q : machine_state -> Prop) (SP pend bits : Z) (lvw stw rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> mem_inv psegs m ->
  rw_cells psegs m (SP + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m (SP + 1204) [C4 (Z_to_bv 64 bits)] ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_NOTE) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U4_FMT)
                   lvw stw rcw (sx32 (Z_to_bv 64 pend)) (sx32 (Z_to_bv 64 bits)) x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_NOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 rcw x10 x11 x12 x13 x14 x15 x16 x17
                   stw lvw x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_PEND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB PR BR MI FP FB K. unfold P_U4_RET_PEND, P_U4_RET_NOTE, P_U4_NOTE, P_U4_FMT in *.
  (* lw a5,1152(sp) ; lw a6,1204(sp) ; auipc a0 ; add a1,a0,fmt ; add a0,sp,504 ; mv a2,s3 ; mv a3,s2 ; mv a4,s1 ; jal dsl_note *)
  do 9 zstep. exact K.
Qed.

(** +0x8f0: back from the note: avail_out < oc -> dsl_report(V, "  out", rc, sc_out, oc - avail_out) | + 0x914  (11-15 dp_s6) *)
Lemma u4_s9 : forall (Q : machine_state -> Prop) (SP pv oc ao sout : Z) (rcw : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> 0 <= ao <= oc -> oc < 2^31 -> 0 <= sout < 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> mem_inv psegs m ->
  rw_cells psegs m (pv + 32) [C4 (Z_to_bv 64 ao)] -> rw_cells psegs m (PDSL_STATICS + 16) [C8 (Z_to_bv 64 sout)] ->
  (oc <= ao ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 ao) x11 x12 x13 x14 x15 x16 x17
                      x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_MSG) fc None m (seg_rom psegs))) ->
  (ao < oc ->
     evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 P_U4_OUT)
                      rcw (Z_to_bv 64 sout) (Z_to_bv 64 (oc - ao)) x15 x16 x17
                      x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P_U4_REPORT) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) rcw x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 (Z_to_bv 64 oc) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_NOTE) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB AOR OCR SOR PV0 PVH MI C32 SO KS KR.
  unfold P_U4_RET_NOTE, P_U4_MSG, P_U4_OUT, P_U4_REPORT, PDSL_STATICS in *.
  replace (AddrU.d_dsl_alloc_armed + 16) with AddrU.d_sc_out in SO by reflexivity.
  (* lw a0,32(s0) ; bgeu a0,s4 *)
  zstep. rewrite (sx32_small ao) by lia.
  zstep.
  destruct (Z_le_gt_dec oc ao) as [GE|LT].
  - br_t B0. try clear B0. apply KS. exact GE.
  - br_f B0. try clear B0.
    (* ld a3,16(s8) ; subw a4,s4,a0 ; auipc a0 ; add a1,a0,"  out" ; add a0,sp,504 ; mv a2,s1 ; jal dsl_report *)
    do 7 zstep. rewrite (swrap32_id (oc - ao)) by lia.
    apply KR; lia.
Qed.

(** +0x914: note_msg(V, s)  (11-15 dp_s7) *)
Lemma u4_s10 : forall (Q : machine_state -> Prop) (SP pv : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 ->
  evt psegs Q (MS (mkR (Z_to_bv 64 P_U4_RET_MSG) (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (SP + 504)) (Z_to_bv 64 pv) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_NOTE_MSG) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB K. unfold P_U4_MSG, P_U4_RET_MSG, P_U4_NOTE_MSG in *.
  (* add a0,sp,504 ; mv a1,s0 ; jal note_msg *)
  zstep. zstep. zstep. exact K.
Qed.

(** +0x920: back from note_msg: next_out := 0 ; avail_out := 0 ; s10 := (rc != 0) ; j + 0x18a8 ; s11 := 1 ; s6 := &V.h[0] ;
    s7 := 255 ; s4 := 8 ; s3 := band B's FNV basis (224(sp)) ; j + 0x2944: the shared tail  (11-15 dp_s8) *)
Lemma u4_s11 : forall (Q : machine_state -> Prop) (SP pv rcv : Z) (w24 w32 : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (y1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrU.img_hi <= SP -> SP + 1312 <= 2^64 -> SP mod 8 = 0 -> -2^31 <= rcv < 2^31 -> 0 < pv -> pv + 112 <= SP -> mem_inv psegs m ->
  rw_cells psegs m (pv + 24) [C8 w24] -> rw_cells psegs m (pv + 32) [C4 w32] ->
  rw_cells psegs m (SP + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)] ->
  (forall m', munch [(pv + 24, pv + 32); (pv + 32, pv + 36)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     rw_cells psegs m' (pv + 24) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (pv + 32) [C4 (Z_to_bv 64 0)] ->
     evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x10 x11 x12 x13 x14 x15 x16 x17
                      x18 (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) x21 (Z_to_bv 64 (SP + 696)) (Z_to_bv 64 255) x24 x25
                      (Z_to_bv 64 (if rcv =? 0 then 0 else 1)) (Z_to_bv 64 1) x28 x29 x30 x31)
           F (Z_to_bv 64 P_ACCT) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR y1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 rcv) x10 x11 x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P_U4_RET_MSG) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB SP8 RR PV0 PVS MI C24 C32 C224 K. unfold P_U4_RET_MSG, P_ACCT, P_FNV_BASIS in *.
  pose proof (munch_refl [(pv + 24, pv + 32); (pv + 32, pv + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* sd zero,24(s0) ; sw zero,32(s0) ; snez s10,s1 *)
  zstep. zstep. zstep.
  rewrite ?(snez_mod4 rcv RR), ?(snez_land4 rcv RR).
  (* j +0x18a8 ; li s11,1 ; add s6,sp,696 ; li s7,255 ; li s4,8 ; ld s3,224(sp) ; j +0x2944 *)
  do 7 zstep.
  eapply K; eassumption.
Qed.
(* ===================================================================== *)
(** ** small pure facts (RULING      restated under their 11-15 names)   *)
(* ===================================================================== *)
(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.105) *)
Lemma implM_prefix' : forall {A} (c : Monad.M PState A) st Q ms,
  evt psegs (fun ms' => implM psegs c st Q ms') ms -> implM psegs c st Q ms.
Proof. intros A c st Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

(** (11-15 D17b/DP/Sp/P_arm_lib.v l.76) *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) d st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** (11-15 D17b/DP/Sp/PA_fr_lib.v l.127) *)
Lemma implMD_pure_bind : forall {A B} (f : DS -> A * DS) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (fst (f d)) (snd (f d))) st Q ms -> implM psegs (bindD (pureD f) k d) st Q ms.
Proof.
  intros A B f k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
  - apply implMD_pure. destruct (f d). apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.125, l.133) *)
Lemma implMD_ret_bind17 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k a d) st Q ms -> implM psegs (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
Lemma implMD_bind_assoc17 : forall {A B C} (m0 : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : A -> MD PState bptr DslZlib.zt DslZlib.zobj B)
    (f : B -> MD PState bptr DslZlib.zt DslZlib.zobj C) (d : DS) st Q ms,
  implM psegs (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegs (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply implM_bind_assoc. exact H. Qed.

(** (11-15 D17b/DP/Sp/P_infO_lib.v l.55-97, l.101, l.111) *)
Lemma zjunk4_rangeO : forall bs : list byte, length bs = 4%nat -> 0 <= zjunk bs < 2^32.
Proof.
  intros bs L. unfold zjunk. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.
Lemma junk4_le4O : forall bs : list byte, length bs = 4%nat -> le4 (Z_to_bv 64 (zjunk bs)) = bs.
Proof.
  intros bs L. unfold le4. pose proof (zjunk4_rangeO bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunk. rewrite <- L. apply Z_to_le_bytes_to_Z.
Qed.
Lemma rw_cells_c8_c4O : forall m A pre (w : word) post,
  rw_cells psegs m A (pre ++ C8 w :: post) ->
  rw_cells psegs m A (pre ++ C4 (Z_to_bv 64 (zjunk (firstn 4 (le8 w)))) :: C4 (Z_to_bv 64 (zjunk (skipn 4 (le8 w)))) :: post).
Proof.
  intros m A pre w post H.
  assert (L8 : length (le8 w) = 8%nat) by apply length_le8.
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. cbn. tauto.
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. f_equal.
    rewrite (junk4_le4O (firstn 4 (le8 w))) by (rewrite length_firstn; lia).
    rewrite (junk4_le4O (skipn 4 (le8 w))) by (rewrite length_skipn; lia).
    rewrite app_assoc, firstn_skipn. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. lia.
Qed.
Lemma rw_cells_C8_eqO : forall m A (x y : word), rw_cells psegs m A [C8 x] -> rw_cells psegs m A [C8 y] -> x = y.
Proof.
  intros m A x y R1 R2.
  pose proof (rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1). pose proof (rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [cells_bytes cbytes] in H1, H2. rewrite !app_nil_r in H1, H2.
  assert (E : le8 x = le8 y).
  { apply List.nth_error_ext. intros i. pose proof (length_le8 x) as Lx. pose proof (length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (le8 x) i)) by lia. rewrite (proj2 (nth_error_None (le8 y) i)) by lia. reflexivity. }
  rewrite <- (le_bytes_to_word_le8 x), <- (le_bytes_to_word_le8 y), E. reflexivity.
Qed.
Lemma mod64_mod32_gdO : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma rw_cells_nil17 : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Ltac li17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); apply mod64_mod32_gdO].
Ltac lu17 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; change (bv_modulus 64) with (2^64); rewrite mod64_mod32_gdO; apply Z.mod_small; clear - H; lia].


(** [hd_get] reads the driver's header table: no machine step (A11P.implMD_hd_getP, restated) *)
Lemma implMD_hd_get11 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms -> implM psegs (bindD (ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec.DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd]. apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
(* ===================================================================== *)
(** ** frame facts (              's restatements of the 11-15 lemmas, word for word; then arm 4's window W4) *)
(* ===================================================================== *)
Section FrU4.
Context {rc : runConstT}.
Lemma presP_trans : forall F W m1 m2 m3, presP F W m1 m2 -> presP F W m2 m3 -> presP F W m1 m3.
Proof.
  intros F W m1 m2 m3 H1 H2 a Ha HC. destruct (H1 a Ha HC) as [E1 W1]. destruct (H2 a Ha HC) as [E2 W2]. split; [congruence| auto].
Qed.
Lemma presP_weakenO : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presP F W m m' -> presP F W' m m'.
Proof.
  intros F W W' m m' HW PR a Ha HC. apply PR; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; exact (H2 (HW a X))]| right; exact HC].
Qed.
Lemma rw_cells_presP_keepO : forall F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegs m A cs -> presP F Wn m m' -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegs m' A cs.
Proof.
  intros F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.
(** (11-15 D17b/DP/Sp/P_fr_lib.v l.211) *)
Lemma to_bytes_length : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.
Lemma arena_chain_blocks_of : forall m head (d : DS) LA, arena_chain psegs m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.
  (** (11-15 D17b/DP/Sp/PA_lib.v l.49 implMD_run_bind) D-monad stepping by a run equation *)
  Lemma implMD_run_bind : forall {A B} (f : MD PState bptr DslZlib.zt DslZlib.zobj A) (g : DS -> A * DS)
      (k : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
    (forall st0, f d st0 = mret (g d) st0) ->
    implM psegs (k (fst (g d)) (snd (g d))) st Q ms -> implM psegs (bindD f k d) st Q ms.
  Proof.
    intros A B f g k d st Q ms RUN H.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = g d /\ s' = st /\ ms' = ms).
    - unfold implM. rewrite RUN. apply impl_ret_ok. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (g d) as [a0 d0]. inversion E; subst. exact H.
  Qed.

  Lemma hstore_dinv : forall (d : DS) i kind (o' : DslZlib.zobj) n',
    dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
    dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
  Proof.
    intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
    apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    - rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
  Qed.

  (** (11-15 D17b/DslSpec/ArmGrowP.v l.48 hstore_mf0) the frame half of an hstore *)
(** hn | DEF_USED stays a u64 (Orig/DP/Sp/P_a10.lor256_u64P, restated: that text has no product in the trial tree) *)
Lemma lor256_u64_4 : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h Hh. assert (N0 : 0 <= Z.lor h 256) by (apply Z.lor_nonneg; lia). split; [exact N0|].
  assert (P0 : 0 < Z.lor h 256).
  { destruct (Z.eq_dec (Z.lor h 256) 0) as [E|NE]; [| lia]. exfalso. apply Z.lor_eq_0_iff in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor h 256) 64 P0)).
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec h 0) as [->|NH]; [cbn; lia|]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
  - cbn. lia.
Qed.

(** the window an arm-4 piece may write at / above SPF: [SPF + P_S_OFF, SPF + P_SAVES_OFF) = the hn word and the line band,
    V, the locals (pend @ +1152, bits @ +1204): winArmP's fourth band (the 11-15 P_infO_lib.v l.145 W17's role, arm 4's
    writes) *)
Definition W4 (F : actxP) (a : Z) : Prop := ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF.
Lemma winVP_W4 : forall F a, winVP F a -> W4 F a.
Proof. intros F a H. unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.
Lemma W4_arm : forall F a, W4 F a -> winArmP F a.
Proof. intros F a H. unfold W4, winArmP in *. right; right; right. exact H. Qed.

(** pscratch back from the three untouched bands, the line band and the locals band (11-15 P_infO_lib.v l.288 pscratch_W17's
    role, with the locals band in the window) *)
Lemma pscratch_W4 : forall F m m' scr sc2 sc3,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] -> presP F (W4 F) m m' ->
  (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) ->
  (exists loc, rw_cells psegs m' (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) -> pscratch F m'.
Proof.
  intros F m m' scr sc2 sc3 AOK S0 S0b S0c PR S1 S2. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [| split; [exact S1| exact S2]]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0b| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
  - exists sc3. eapply (rw_cells_presP_keepO F (W4 F) m m'); [exact S0c| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W4, P_S_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
Qed.

(** the line band from the hn word and the rest (         's hn_band_of_parts with arm 4's C8 hn word) *)
Lemma hn_band8 : forall F m (w : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + 264) [C8 w] -> rw_cells psegs m (ac_sp F + 272) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m w h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + 264) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 264 + Z.of_nat 8) with (ac_sp F + 272) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. unfold P_S_OFF. exact Y.
Qed.

(** the locals band from its five parts: pend @ +1152, [+1156, +1160), [+1160, +1200), [+1200, +1204), bits @ +1204 *)
Lemma loc_band_of_parts : forall F m (p0 p1 b0 b1 : word) (mid : list byte),
  rw_cells psegs m (ac_sp F + 1152) [C4 p0] -> rw_cells psegs m (ac_sp F + 1156) [C4 p1; CB 40 mid; C4 b0] ->
  rw_cells psegs m (ac_sp F + 1204) [C4 b1] ->
  exists loc, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc].
Proof.
  intros F m p0 p1 b0 b1 mid W0 WM W1.
  assert (X : rw_cells psegs m (ac_sp F + 1152) ([] ++ [C4 p0; C4 p1; CB 40 mid; C4 b0; C4 b1] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W0|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 1152 + Z.of_nat 4) with (ac_sp F + 1156) by lia.
    apply (proj2 (rw_cells_app psegs _ _ [_; _; _] _)). split; [exact WM|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + 1156 + Z.of_nat 48) with (ac_sp F + 1204) by lia. exact W1. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. unfold P_LOCALS_OFF. exact Y.
Qed.

(** stores inside W4 keep everything outside W4 (11-15 P_infO_lib.v l.264 presP_armS, for a list of intervals) *)
Lemma presP_armW4 : forall F st L m m' W,
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => ac_sp F + P_S_OFF <= fst iv /\ snd iv <= ac_sp F + P_SAVES_OFF) W -> presP F (W4 F) m m'.
Proof.
  intros F st L m m' W HP AOK MU WM FW a Ha HC. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB).
  pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  assert (NW : ~ (ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF)).
  { unfold pclient, W4, plib_w, PRELRO_LO, GLOBALS_TOP, P_S_OFF, P_SAVES_OFF, ARM_STACK_P in *.
    destruct HC as [[X1 X2]|[HC|[HC _]]].
    - exact X2.
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _).
      lia.
    - lia. }
  clear - FW NW. induction FW as [|[l h] W' X FW' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
  split; [intros R; apply NW; lia| exact IH].
Qed.


(** the constant bands across a store into the line band (11-15 PA_minv.v l.138 pconsts_transport, over the three UBSan bands) *)
Lemma pconsts_transport : forall F m m' W, PCONSTS_any F m -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (ac_sp F + P_BANDC_OFF) 16 -> disjoint_from W (ac_sp F + P_BAND_OFF) 48 -> disjoint_from W (ac_sp F + P_BANDB_OFF) 112 ->
  PCONSTS_any F m'.
Proof.
  intros F m m' W (af & rp & B1 & B2 & B3) MU WM D1 D2 D3. exists af, rp. unfold PCONSTS in *.
  split; [| split].
  - eapply rw_cells_transport; [exact B1| exact MU| exact WM|]. exact D1.
  - eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. exact D2.
  - eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. exact D3.
Qed.
End FrU4.

(* the operand reads on the model side (    / sibling text):          's src/U_A19_proof.v Section Reads (u8_pre_ofA = 11-15
   D17b/DP/Sp/PA_lib.v l.73 over the r2 UBSan vocabulary; u8D_cases, vm_rel_pc, vm_rel_pc0, u8_step), word for word but
   for its local name u19_v1 c written out as set_pc c (u8_pc c) *)
Section Reads.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** (11-15 D17b/DP/Sp/PA_lib.v l.73 u8_pre_ofA, over the r2 UBSan vocabulary) the operand-read precondition from the
      opened invariant *)
  Lemma u8_pre_ofA : forall F (d : DS) st m c LA LBL,
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    vmc_wf c /\ u8_pre (ac_sp F + P_V_OFF) c (to_bytes (d_prog d)) /\ 0 < ac_pay F /\ ac_pay F + zlength (d_prog d) <= ATOP.
  Proof.
    intros F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL. pose proof (vw_cur _ WF) as CUR.
    assert (ZL : 0 <= zlength (d_cfg d) /\ 0 <= zlength (d_prog d)) by (unfold zlength; Lia.lia).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try Lia.lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    split; [exact WFC|]. split; [| Lia.lia].
    unfold u8_pre, VSIZE. rewrite E1, E2, E3, E5. unfold zlength in *. rewrite to_bytes_length.
    split; [exact WFC|]. split; [Z.div_mod_to_equations; Lia.lia|]. repeat split; try Lia.lia.
  Qed.

  (** the model's u8D in its two cases *)
  Lemma u8D_cases : forall (d : DS),
    (d_fe d <= d_pc d /\ u8D d = (0, d)) \/ (d_pc d < d_fe d /\ u8D d = (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).
  Proof. intros d. unfold u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)); [left| right]; split; auto; lia. Qed.

  (** vm_rel across a cursor move on both sides *)
  Lemma vm_rel_pc : forall PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
  Proof.
    intros PAY CFG d c x R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc
         d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr
         d_last_rc d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_rng d_live d_h d_bits d_nbits sd_pc].
    repeat split; assumption.
  Qed.

  Lemma vm_rel_pc0 : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG d (set_pc c (d_pc d)).
  Proof.
    intros PAY CFG d c R. unfold vm_rel in *.
    destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                   & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E28 & E29).
    cbn [mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max mv_budget mv_steps
         mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_live mv_h mv_bits mv_nbits set_pc].
    repeat split; assumption || reflexivity.
  Qed.

  (** one dsl_u8 on the model side against V's cell record: the byte, the relation, dinv, the graded frame, the kept fields *)
  Lemma u8_step : forall PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> dinv d ->
    fst (u8D d) = u8_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (u8D d)) (set_pc c (u8_pc c)) /\ dinv (snd (u8D d)) /\ mf 0 d (snd (u8D d))
    /\ d_arena (snd (u8D d)) = d_arena d /\ d_h (snd (u8D d)) = d_h d /\ d_t (snd (u8D d)) = d_t d
    /\ d_blocks (snd (u8D d)) = d_blocks d /\ d_prog (snd (u8D d)) = d_prog d /\ d_cfg (snd (u8D d)) = d_cfg d
    /\ d_sched32 (snd (u8D d)) = d_sched32 d /\ d_alloc_n (snd (u8D d)) = d_alloc_n d /\ d_out_bytes (snd (u8D d)) = d_out_bytes d.
  Proof.
    intros PAY CFG d c R DI. pose proof (di_wf _ DI) as W. pose proof (vw_cur _ W) as CUR. pose proof (vw_prog _ W) as FB.
    pose proof R as (E1 & E2 & E3 & E4 & E5 & _).
    unfold u8_val, u8_pc. rewrite E3, E5.
    destruct (u8D_cases d) as [[LE EU]|[LT EU]]; rewrite EU; cbn [fst snd].
    - replace (d_pc d <? d_fe d) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [apply vm_rel_pc0; exact R|]. split; [exact DI|]. split; [apply mf_refl; lia|].
      repeat split; reflexivity.
    - replace (d_pc d <? d_fe d) with true by (symmetry; apply Z.ltb_lt; lia).
      split; [symmetry; apply zbyte_at_to_bytes; [exact FB| lia]|]. split; [apply vm_rel_pc; exact R|].
      split.
      { destruct DI as [W' L A H00 HB HI]. destruct W'. destruct d; cbn in *.
        constructor; [constructor| | | | |]; cbn in *; try assumption; lia. }
      split; [destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity|].
      repeat split; reflexivity.
  Qed.
End Reads.
(* ===================================================================== *)
(** ** arm 4, r2 UBSan                                                    *)
(* ===================================================================== *)
(* ===================================================================== *)
(** **           (for            , the     's        help): the tail's small facts (     restated, 11-15 sources named) *)
(* ===================================================================== *)
(** (11-15 D17b/DslSpec/ArmGrowP.v l.48 hstore_mf0) the frame half of an hstore *)
Lemma hstore_mf0_4 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/P_dquery.v l.106 pend_cells11) deflatePending's two cells hold the model's values on every path *)
Lemma pend_cells4 : forall ds rcv p b, DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold DeflateApi2.deflatePending14_m in E.
  destruct (Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

(** (11-15 D17b/DP/Sp/P_dquery.v l.88, l.97) %u / %d of a sign-extended 32-bit value read its low 32 bits *)
Lemma sx32_u32_low4 : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.
Lemma sx32_i32_low4 : forall b, -2^31 <= b < 2^31 -> bv_unsigned (sx32 (Z_to_bv 64 b)) mod 2^32 = b mod 2^32.
Proof.
  intros b Hb. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. change (2^31) with 2147483648 in *. Z.div_mod_to_equations. nia.
Qed.

(** (11-15 D17b/DP/Sp/P_dparams.v l.238-257) the note's line, dsl.c "def_params lvl=%d st=%d rc=%d pend=%u bits=%d\n", stated on
    the model's own text (no new definition) *)
Lemma zline_dparams4 : forall lvl st rc pend bits,
  -2^31 <= lvl < 2^31 -> -2^31 <= st < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  renders ZF_def_params_lvl [PA_i lvl; PA_i st; PA_i rc; PA_u pend; PA_i bits]
    (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
     ++ s" bits=" ++ sdecZ bits ++ nl).
Proof. intros. unfold nl. pp_zline. Qed.
Lemma dparams_line4_len : forall lvl st rc pend bits,
  1 <= zlength (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend=" ++ udecZ pend
                ++ s" bits=" ++ sdecZ bits ++ nl) <= 239.
Proof.
  intros. unfold zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length lvl) as L1.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length st) as L2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length rc) as L3.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.udecZ_length pend) as L4.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.sdecZ_length bits) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ lvl). generalize dependent (sdecZ st). generalize dependent (sdecZ rc).
  generalize dependent (udecZ pend). generalize dependent (sdecZ bits). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma dparams_line4_bytes : forall lvl st rc pend bits,
  Forall (fun ch => 0 <= ch < 256) (s"def_params lvl=" ++ sdecZ lvl ++ s" st=" ++ sdecZ st ++ s" rc=" ++ sdecZ rc ++ s" pend="
                                    ++ udecZ pend ++ s" bits=" ++ sdecZ bits ++ nl).
Proof.
  intros. unfold nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** the D-state after a note (du/note_siteG_r2's vnote_d_r2 = D17b/DU/Tr2/Sp/PA_model.vnote_d): its counters and its table
    (         's vnote_d_r2_pcfe; 11-15 P_infO_lib.v l.119 vnote_d_pcfeO) *)
Lemma vnote_d_pcfe4 : forall fold l (d : DS),
  d_pc (vnote_d_r2 fold l d) = d_pc d /\ d_fe (vnote_d_r2 fold l d) = d_fe d /\ d_out_bytes (vnote_d_r2 fold l d) = d_out_bytes d + zlength l
  /\ d_h (vnote_d_r2 fold l d) = d_h d.
Proof.
  intros fold l d. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d.
  destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; cbn; repeat split; reflexivity.
Qed.
Lemma pws_vnote4 : forall fold l v n e, pws (vnote_vmc_f_r2 fold l v n e) = pws v.
Proof. intros fold l v n e. unfold pws, OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.P_vnote.vnote_vmc_f. destruct v; reflexivity. Qed.
Section HelpU4.
Context {rc : runConstT}.
(** the window of the tail's stack writes from m5 on: V and the two locals deflatePending writes (pend @ +1152, bits @ +1204) *)
Definition W4V (F : actxP) (a : Z) : Prop :=
  winVP F a \/ (ac_sp F + 1152 <= a < ac_sp F + 1156) \/ (ac_sp F + 1204 <= a < ac_sp F + 1208).
Lemma W4V_W4 : forall F a, W4V F a -> W4 F a.
Proof. intros F a [X|[X|X]]; unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. Qed.
(** a library block is apart from every caller block (RHEAP: ids distinct, ranges disjoint;          's presP_heap_strmO core) *)
Lemma heap_not_client4 : forall F st (LA LBL : list block) m b,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> In b (lib_arena LA) ->
  forall a, blk_addr b <= a < blk_addr b + blk_size b -> ~ in_block (ac_lb F) a.
Proof.
  intros F st LA LBL m b HP Hb a Ha (b' & Hb' & Hr).
  assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
  assert (Hb'L : In b' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb').
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NE : blk_id b' <> blk_id b).
  { exact (nodup_map_split blk_id (ac_lb F) (LA ++ LBL) b' b ND Hb' ltac:(apply in_or_app; left; apply In_lib_arena; exact Hb)). }
  destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ b' b HP Hb'L INb NE); lia.
Qed.
(** stores confined to a non-client range below ATOP and outside the image keep presP for ANY window (         's
    presP_heap_strmO, for a list of intervals) *)
Lemma presP_outside4 : forall F m m' (W : Z -> Prop) lo hi (IV : list (Z * Z)),
  pactx_ok F -> (forall a, lo <= a < hi -> ~ in_block (ac_lb F) a) -> hi <= ATOP -> (hi <= 65536 \/ 458752 <= lo) ->
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= hi) IV ->
  munch IV m m' -> wmono psegs m m' -> presP F W m m'.
Proof.
  intros F m m' W lo hi IV AOK NLB HT HI FI MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (NB : ~ (lo <= a < hi)).
  { intros Hin. unfold pclient in HC. destruct HC as [[HS _]|[HC|[HC _]]].
    - lia.
    - exact (NLB a Hin HC).
    - unfold GLOBALS_TOP, PRELRO_LO in HC. lia. }
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  clear - FI NB. induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X.
  split; [intros R; apply NB; lia| exact IH].
Qed.
(** stack stores at/above SPF inside a window W keep presP for W (presP_armW4 for any window) *)
Lemma presP_stackwin4 : forall F st L m m' (W : Z -> Prop) (IV : list (Z * Z)),
  RHEAP st (ac_lb F ++ L) m -> pactx_ok F ->
  Forall (fun iv : Z * Z => ac_sp F <= fst iv /\ forall a, fst iv <= a < snd iv -> W a) IV ->
  munch IV m m' -> wmono psegs m m' -> presP F W m m'.
Proof.
  intros F st L m m' W IV HP AOK FI MU WM a Ha HC.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. clear MU WM.
  induction FI as [|[l h] IV' X FI' IH]; cbn [outside]; [exact I|]. cbn [fst snd] in X. destruct X as (X1 & X3).
  split; [| exact IH].
  intros R. unfold pclient in HC. destruct HC as [[HS NW]|[HC|[HC _]]].
  - exact (NW (X3 a R)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
  - unfold GLOBALS_TOP, PRELRO_LO in HC. lia.
Qed.
(** band B's tenth word (SPF + 152 + 72 = SPF + 224) is the FNV basis (D17b/DU/Tr2/PSpFrame.const_cellsB) *)
Lemma fnv_cell4 : forall F m, PCONSTS_any F m -> rw_cells psegs m (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)].
Proof.
  intros F m (af & rp & _ & _ & BB). unfold const_cellsB in BB.
  pose proof (proj1 (rw_cells_app psegs _ _ [_; _; _; _; _; _; _; _; _] _) BB) as [_ BR]. cbn [cells_size csize Nat.add] in BR.
  pose proof (proj1 (rw_cells_app psegs _ _ [_] _) BR) as [BF _].
  replace (ac_sp F + P_BANDB_OFF + Z.of_nat 72) with (ac_sp F + 224) in BF by (unfold P_BANDB_OFF; lia). exact BF.
Qed.
End HelpU4.

(** note_msg's line is at most one clipped line (         's nm_line_r2_len; 11-15 P_dparams.v l.259) *)
Lemma nm_line4_len : forall z, zlength (nm_lineP_r2 z) <= 239.
Proof.
  intros z. unfold nm_lineP_r2. destruct (zs_msg z =? MSG_NULL).
  - vm_compute. discriminate.
  - unfold zlength. rewrite length_firstn. lia.
Qed.
Section ArmU4.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : MEM -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (**      the arm_machP fields the proof uses (D17b/DU/Tr2/ArmStmtP.arm_machP lr_frame, lr_vm, lr_zstrm), over the free
      librep; 11-15: LR_FRAME / LR_VM (P_dparams.v l.345-346, Let-bound from LibRepP), def_slot_lowO's footprint (l.822) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
      d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis LR_ZSTRM : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
      lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t.
  (**      lr_kinds and lr_hp_some (the hset site's FIRST premise and its hp fact; 11-15 LibRepP.lux_* through LIBX) *)
  Hypothesis LR_KINDS : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
      (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
      /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
      /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs)).
  Hypothesis LR_HP_SOME : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv.
  (**      towrite (the note / report sites); 11-15 TW (P_dparams.v l.311) *)
  Hypothesis TW : towrite_stmt.
  (** R4 /      the r2 model op (         's ZArmsGen.op_def_params_r2 = dsl.c fa6ddf48 l.897-930: the 11-15 op_def_params
      without the three refusals D2 / 14x / C1, which r2 does not make; z_stepD_all dispatches 4 to it); 11-15 Z4
      (P_dparams.v l.343) *)
  Hypothesis Z4 : zstepD 4%N = ZArmsGen.op_def_params_r2 raw_malloc raw_free ps_so set_so_ps.
  (** R3 /     sites (sites/du) *)
  Hypothesis want_def_site_stmtO_r2 : want_def_site_stmtO_r2_stmt librep hp.          (* 11-15 WD l.316 *)
  Hypothesis hset_siteA_r2 : hset_siteA_r2_stmt hp.                                   (* 11-15 DU A_hset.hset_siteA; plain: the inline scan *)
  Hypothesis deflateParams_siteO_r2 : deflateParams_siteO_r2_stmt librep hp.          (* 11-15 ZD2 l.314 + l.821-979 *)
  Hypothesis deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp.        (* 11-15 ZD l.313 *)
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.                                      (* 11-15 A_noteGO.note_siteG *)
  Hypothesis report_siteGP_r2 : report_siteGP_r2_stmt.                                (* 11-15 A_reportGO.report_siteGP *)
  Hypothesis note_msg_siteO_r2 : note_msg_siteO_r2_stmt.                              (* 11-15 PA_notemsg.note_msg_siteO *)
  Hypothesis minvc_reframe_r2 : minvc_reframe_r2_stmt librep hp.                      (* 11-15 PA_fr_lib.minvc_reframe *)
  Hypothesis minvc_reframe_h_r2 : minvc_reframe_h_r2_stmt librep hp.                  (* 11-15 A_sitesHP.minvc_reframe_h *)
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.              (* 11-15 tail_generic + ACCT l.347 *)
  (**     librep theme facts (sites/du) *)
  Hypothesis LibRepCur_def_cells_r2 : LibRepCur_def_cells_r2_stmt librep hp.          (* 11-15 SDC l.323 *)
  Hypothesis LibRepCur_def_frame_r2 : LibRepCur_def_frame_r2_stmt librep hp.          (* 11-15 SDCF l.324 *)
  Hypothesis LibRepCur_def_rdi_r2 : LibRepCur_def_rdi_r2_stmt librep hp.              (* 11-15 SREP_DEF_RDI_P l.320 *)
  Hypothesis LibRepCur_def_align_r2 : LibRepCur_def_align_r2_stmt librep hp.          (* 11-15 DU A4_head.a4_s4's pv mod 8 *)
  Hypothesis LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep.                               (* 11-15 lrx_set_n4 l.357 *)
  (* the block fact dsk_blk of want_def's stream comes from the budget pre by the image-free 11-15 D17b/DslSpec/BlkSite.v
     (want_def_site_blk_pre l.53, built in      ), as the 11-15 UBSan arm 4 (package D17b/DU/Sp/A4.v l.1-21): no hypothesis *)
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.                                     (* 11-15 SREP_DEF_ZS_P l.329, msg cell *)
  Hypothesis LR_WORDS_APART : LR_WORDS_APART_stmt librep.                             (* 11-15 LUX_WORDS4 l.350 *)

  #[local] Abbreviation MINVC := (MemInvPc librep hp).

  (** the relation over stores inside [lo, SPF + P_SAVES_OFF) (the locals band included):          's minvc_stepA (its
      published proof         , l.875-920: Tr2/Pf/P_fr_lib.minv_reframe's proof with that bound and the cell record kept), over
      the r2 UBSan vocabulary and       's built D17b/DU/Tr2/Sp/P_fr_lib frame lemmas (qualified;    's one P_fr_lib); 11-15 source
      D17b/DP/Sp/P_dquery.v l.164-219 minvc_step1240, whose name it keeps (   ). *)
  Lemma minvc_step1240 : forall F (d d' : DS) st m m' W (c c' : vmc),
    pactx_ok F -> MINVC F d st m c -> PCONSTS_any F m' ->
    munch W m m' -> wmono psegs m m' -> P_fr_lib.wbelow W (ac_lo F) (ac_sp F + P_SAVES_OFF) -> mem_inv psegs m' ->
    stk psegs m' (ac_lo F) (ac_sp F) ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    MINVC F d' st m' c'.
  Proof.
    intros F d d' st m m' W c c' AOK MC BAND' MU WM WB MI' ST' V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_SAVES_OFF in *.
    exists LA, LBL, errv.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (P_fr_lib.arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (P_fr_lib.scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WB| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply P_fr_lib.wbelow_outside; [exact WB| lia]. }
    split. { rewrite <- EC in *. unfold allocinj_cells. rewrite EC, ES, EN. eapply P_fr_lib.allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]. }
    split; [eapply P_fr_lib.stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (P_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (P_fr_lib.bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply P_fr_lib.wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply P_fr_lib.stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply P_fr_lib.prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (**           (the     's        help): the arm's last piece, the same for both output branches, from +0x914 (note_msg) to the
      shared tail: note_msg (the DU site; LR_DEF_MSG's msg cell), ret (rc_okZ rc): +0x920 the out cursors cleared
      (LibRepCur_def_frame_r2), the loop registers, j +0x2944, the accounting (acct_post_generic_r2). A named lemma so that
      U_A04_core's Qed checks it once (     (4)). *)
  Lemma u4_tail_msg : forall (F : actxP) (d : DS) (m m5 m12 : MEM) (slot : N) (zr : ZRet) (ds' : deflate_state)
      (hnv pv pend pbits k Az tz : Z) (scr sc2 sc3 h2 lo1 : list byte) (hw j1 j2 : word)
      (dX : DS) (stX : PState) (mX : MEM) (cX : vmc)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 : word) (FRX : bvmap 5 word) (fcX : bv 32),
    pactx_ok F -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    (slot < 16)%N -> -2^31 <= zr_rc zr < 2^31 ->
    0 < pv -> pv + 112 <= ATOP -> Az + 16 <= pv -> pv + 112 <= Az + tz -> Az + tz <= ATOP -> (Az + tz <= 65536 \/ 458752 <= Az) ->
    (forall a, Az <= a < Az + tz -> ~ in_block (ac_lb F) a) ->
    rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] -> rw_cells psegs m (ac_sp F + 144) [CB 8 sc3] ->
    presP F (W4 F) m m5 ->
    rw_cells psegs m5 (ac_sp F + 264) [C8 hw] -> rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2] ->
    rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2] ->
    rw_cells psegs m12 (ac_sp F + 1152) [C4 (Z_to_bv 64 pend)] -> rw_cells psegs m12 (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)] ->
    presP F (W4V F) m5 mX -> presP F (winVP F) m12 mX ->
    MINVC F dX stX mX cX -> dinv dX -> mf k d dX -> 0 <= k -> 239 * (k + 1) <= ARM_OUT_MAX -> d_pc dX <= d_fe dX ->
    d_out_bytes dX + 239 < 2^63 ->
    nthN slot (d_h dX) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} ->
    nthN slot (pws cX) 0 = pv -> frm0 fcX ->
    evt psegs (fun ms' => implM psegs ((ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr) ;;; ret (rc_okZ (zr_rc zr))) dX) stX
                  (fun (r : Z * DS) (st' : PState) (ms'0 : machine_state) =>
                     implM psegs (accountD (Z.of_N 4) (fst r) (snd r)) st'
                       (arm_postP librep hp F 4%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr))
               x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (Z_to_bv 64 (Z.of_N 4)) x22 x23 (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 x27 x28 x29 x30 x31)
          FRX (Z_to_bv 64 P_U4_MSG) fcX None mX (seg_rom psegs)).
  Proof.
    intros F d m m5 m12 slot zr ds' hnv pv pend pbits k Az tz scr sc2 sc3 h2 lo1 hw j1 j2 dX stX mX cX
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 FRX fcX
           AOK NOK NLE NSK SLT RCR PVP' PVT Z1 Z2 R4z R5z NLB SB0 SB0b SB0c PR05 HN5 SH2_5 LM_5 LP12 LB12 PR5X PR12X
           MCX DIX MFX K0 KAO PCX OBX NTHX PWSX FRMX.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in NTHX.
        (* ==== +0x914: note_msg(V, s) (the DU site; LR_DEF_MSG gives the stream's msg cell) ==== *)
    pose proof MCX as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY
                         & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct (LR_DEF_MSG mX dX (pws cX) LA LBL slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) LR SLT NTHX) as (ma & ZM & MSG & PV8).
    rewrite PWSX in MSG, PV8.
    eapply (u4_s10 _ (ac_sp F) pv mX FRX fcX); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (note_msg_siteO_r2 librep hp LR_FRAME LR_VM TW F dX stX mX cX (zr_strm zr) pv ma);
        [ exact AOK | exact MCX | exact ZM | exact MSG | exact PV8 | clear - PVP'; lia | clear - Z2 R4z CE; lia
        | clear - OBX; lia | exact FRMX ]. }
    cbv beta. intros [] dy sty msy POY.
    destruct POY as (o0y & o1y & o2y & q0y & q1y & q2y & q3y & q4y & q5y & q6y & q7y & o3y & o4y & o5y
                        & o6y & FRY & fcy & my & -> & FRMY & EdY & MCY & FRcY & PRY & MUY & WMY).
    cbn [snd] in EdY. subst dy. cbn [snd] in MCY.
    set (ly := nm_lineP_r2 (zr_strm zr)).
    assert (LLY : zlength ly <= 239) by (subst ly; apply nm_line4_len).
    pose proof (vnote_d_pcfe4 true ly dX) as (PY & FY & OY & HY).
    assert (DIY : dinv (vnote_d_r2 true ly dX)) by (apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [exact LLY| clear - OBX; lia| exact DIX]).
    assert (MFY : mf (k + 1) d (vnote_d_r2 true ly dX)).
    { eapply mf_trans; [exact MFX| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [exact LLY| exact PCX]| lia| lia]. }
    set (dy := vnote_d_r2 true ly dX).
    set (cy := vnote_vmc_f_r2 true ly cX (zlength ly) (vnote_emitted_r2 cX (zlength ly))).
    assert (PWSY : nthN slot (pws cy) 0 = pv) by (subst cy; rewrite pws_vnote4; exact PWSX).
    assert (NTHY : nthN slot (d_h dy) h_empty = e2) by (subst dy; rewrite HY; exact NTHX).
    assert (HPSY : h_p (nthN slot (d_h dy) h_empty) = Some (ZO_def (zr_strm zr) ds')) by (rewrite NTHY; reflexivity).
    rewrite (ret_pc_even P_U4_RET_MSG) by (unfold P_U4_RET_MSG; cbn; lia).
    (* ==== ret (rc_okZ rc): +0x920 the out cursors cleared, the loop registers, j +0x2944 (the shared tail) ==== *)
    apply implMD_ret.
    pose proof MCY as (LAy & LBLy & errvy & Vy & RELy & WFy & BANDy & CHy & SCRy & HPy & LRy & AEFy & SOy
                          & PAYy & CFGy & IB1y & IB2y & IB3y & ERRy & UPy & URy & MEMIy & STy & AUXy).
    destruct (LibRepCur_def_cells_r2 F dy sty my cy slot (zr_strm zr) ds' AOK MCY SLT HPSY)
      as (_ & _ & niy & aiy & noy & aoy & CNIY & CAIY & CNOY & CAOY).
    rewrite PWSY in CNIY, CAIY, CNOY, CAOY. rewrite Z.add_0_r in CNIY.
    (* band B's FNV basis word at SPF + 224 *)
    assert (FNVY : rw_cells psegs my (ac_sp F + 224) [C8 (Z_to_bv 64 P_FNV_BASIS)]) by (eapply fnv_cell4; exact BANDy).
    eapply (u4_s11 _ (ac_sp F) pv (zr_rc zr) noy aoy my FRY fcy);
      [ clear - CE AL ALO; lia | clear - AAB AB47; lia | clear - A16; Z.div_mod_to_equations; lia | exact RCR | exact PVP'
      | clear - PVT CE AL ALO; lia | exact MEMIy | exact CNOY | exact CAOY | exact FNVY | ].
    intros mz MUZ WMZ MIZ CNOZ CAOZ.
    assert (MCZ : MINVC F dy sty mz cy).
    { eapply (LibRepCur_def_frame_r2 F dy sty my mz cy slot (zr_strm zr) ds' niy aiy (Z_to_bv 64 0) (Z_to_bv 64 0) AOK MCY SLT HPSY);
        [| exact WMZ| exact MIZ| ].
      - rewrite PWSY. eapply munch_weaken; [| exact MUZ]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
        destruct Ox as (O1 & O2 & _). refine (conj _ (conj _ I)); clear - O2; lia.
      - rewrite PWSY. unfold zs_curwR. rewrite Z.add_0_r.
        split; [eapply rw_cells_transport; [exact CNIY| exact MUZ| exact WMZ| cbn; clear; lia]|].
        split; [eapply rw_cells_transport; [exact CAIY| exact MUZ| exact WMZ| cbn; clear; lia]|].
        split; [exact CNOZ| exact CAOZ]. }
    (* ---- the windows to the end: W4V from m5 (the line band, the locals' middle), winVP from m12 (pend / bits) ---- *)
    assert (PRYZ : forall W, presP F W my mz).
    { intros W. eapply (presP_outside4 F my mz W Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MUZ| exact WMZ].
      repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
    assert (PR5Z : presP F (W4V F) m5 mz).
    { eapply presP_trans; [exact PR5X|]. 
      eapply presP_trans; [eapply presP_weakenO; [| exact PRY]; intros a X; left; exact X| exact (PRYZ (W4V F))]. }
    assert (PR12Z : presP F (winVP F) m12 mz).
    { eapply presP_trans; [exact PR12X|]. eapply presP_trans; [exact PRY| exact (PRYZ (winVP F))]. }
    assert (KEEP5 : forall A cs, rw_cells psegs m5 A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
                       (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W4V F a) -> rw_cells psegs mz A cs).
    { intros A cs R HA1 HA2 NW. exact (rw_cells_presP_keepO F (W4V F) m5 mz A cs R PR5Z HA1 HA2 NW). }
    assert (HNZ : rw_cells psegs mz (ac_sp F + 264) [C8 hw]).
    { apply KEEP5; [exact HN5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (SH2Z : rw_cells psegs mz (ac_sp F + 272) [CB 232 h2]).
    { apply KEEP5; [exact SH2_5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LMZ : rw_cells psegs mz (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
    { apply KEEP5; [exact LM_5| clear; lia| cbn; clear - AAB AB47; lia|]. intros a Ha X. cbn in Ha. unfold W4V, winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LPZ : rw_cells psegs mz (ac_sp F + 1152) [C4 (Z_to_bv 64 pend)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m12 mz); [exact LP12| exact PR12Z| clear; lia| cbn; clear - AAB AB47; lia|].
      intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (LBZ : rw_cells psegs mz (ac_sp F + 1204) [C4 (Z_to_bv 64 pbits)]).
    { eapply (rw_cells_presP_keepO F (winVP F) m12 mz); [exact LB12| exact PR12Z| clear; lia| cbn; clear - AAB AB47; lia|].
      intros a Ha X. cbn in Ha. unfold winVP, P_V_OFF in X. clear - Ha X; lia. }
    assert (PR0Z : presP F (W4 F) m mz) by (eapply presP_trans; [exact PR05| eapply presP_weakenO; [exact (W4V_W4 F)| exact PR5Z]]).
    pose proof (pscratch_W4 F m mz scr sc2 sc3 AOK SB0 SB0b SB0c PR0Z (hn_band8 F mz _ h2 HNZ SH2Z)
                  (loc_band_of_parts F mz _ _ _ _ lo1 LPZ LMZ LBZ)) as PSCRZ.
    assert (PRAZ : presP F (winArmP F) m mz) by (eapply presP_weakenO; [exact (W4_arm F)| exact PR0Z]).
    assert (AFZ : arm_frame d dy) by (eapply mf_arm_frame; [exact MFY| exact KAO]).
    assert (RCB : 0 <= rc_okZ (zr_rc zr) <= 2) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); clear; lia).
    replace (if zr_rc zr =? 0 then 0 else 1) with (rc_okZ (zr_rc zr)) by (unfold rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (zr_rc zr =? 0); reflexivity).
    (* ==== the accounting; target_run+0x2944 the shared tail (acct_post_generic_r2) ==== *)
    apply evt_done. cbn [fst snd].
    rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
    pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 4%N d dy m mz sty cy (rc_okZ (zr_rc zr))) as TL.
    unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
    eapply TL. unfold acct_pre.
    refine (conj AOK (conj NOK (conj NLE (conj NSK (conj RCB (conj _ (conj MCZ (conj PSCRZ (conj PRAZ (conj DIY (conj AFZ FRMY))))))))))).
    cbn; clear; lia.
  Qed.
  (**      step 4 (              r49b RED         the core Qed 2.063 s u at load 139):          's tail after the
      deflatePending post as one Section lemma (statement = the context and goal printed by `Show.` at the cut, cut down
      to what the tail and the goal name), so U_A04_core's Qed no longer re-checks it *)
  Lemma u4_tail_pend :
    forall (F : actxP),
    forall (d : DS),
    forall (st : PState),
    forall (m : MEM),
    forall (AOK : pactx_ok F),
    forall (c : vmc),
    forall (scr : list byte),
    forall (SB0 : rw_cells psegs m (ac_sp F) [CB 48 scr]),
    forall (sc2 : list byte),
    forall (SB0b : rw_cells psegs m (ac_sp F + 64) [CB 32 sc2]),
    forall (sc3 : list byte),
    forall (SB0c : rw_cells psegs m (ac_sp F + 144) [CB 8 sc3]),
    forall (hl : list byte),
    forall (loc : list byte),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (V : VATU m (ac_sp F + P_V_OFF) c),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (CE : ATOP <= ac_lo F),
    forall (ALO : ac_lo F + 65536 <= ac_sp F),
    forall (AAB : ac_sp F + 1312 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM3 : d_out_bytes d + 239 * 64 < 2 ^ 62),
    let h2 : list byte := firstn 232 (skipn 8 hl) in
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (st2 : PState),
    forall (FR2 : bvmap 5 word),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (SLT : (slot < 16)%N),
    let lo0 : list byte := firstn 8 loc in
    let lo1 : list byte := firstn 40 (skipn 8 loc) in
    let lo2 : list byte := firstn 8 (skipn 40 (skipn 8 loc)) in
    let j1 : word := Z_to_bv 64 (zjunk (skipn 4 (le8 (Z_to_bv 64 (zjunk (firstn 8 lo0)))))) in
    let j2 : word := Z_to_bv 64 (zjunk (firstn 4 (le8 (Z_to_bv 64 (zjunk (firstn 8 lo2)))))) in
    forall (A2 : Z),
    forall (Y1 : 0 < A2),
    forall (Y4 : A2 + 16400 <= ATOP),
    forall (Y5 : A2 + 16400 <= 65536 ∨ 458752 <= A2),
    forall (b0 : Z),
    forall (b1 : Z),
    forall (d4 : DS),
    let c4 : vmc := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2))) in
    forall (m4 : MEM),
    forall (LM_4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]),
    forall (HN_4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned (wz hnv)))]),
    forall (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]),
    forall (MF04 : mf 6 d d4),
    forall (m5 : MEM),
    forall (MU5 : munch [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)] m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PR05 : presP F (W4 F) m m5),
    forall (LA5 LBL5 : list block),
    forall (HP5 : RHEAP st2 (ac_lb F ++ LA5 ++ LBL5) m5),
    let e1 : handle zobj := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |} in
    let d5 : DS := sd_h d4 (set_nthN slot (d_h d4) e1) in
    forall (m6 : MEM),
    forall (MU6 : munch [(ac_sp F + 504 + 192, ac_sp F + 504 + 576)] m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    let c5 : vmc := set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (h_kind e1, pv, Z.lor hnv 256)) in
    forall (LA6 LBL6 : list block),
    forall (HP6 : RHEAP st2 (ac_lb F ++ LA6 ++ LBL6) m6),
    forall (pz : bptr),
    forall (Az tz : Z),
    forall (INz : In (pz, Az, tz) (lib_arena LA6)),
    forall (Z1 : Az + 16 <= pv),
    forall (Z2 : pv + 112 <= Az + tz),
    forall (R4z : Az + tz <= ATOP),
    forall (R5z : Az + tz <= 65536 ∨ 458752 <= Az),
    forall (PVP' : 0 < pv),
    forall (PVT : pv + 112 <= ATOP),
    forall (no : word),
    forall (m7 : MEM),
    forall (MU7 : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32)] m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (lo : Z),
    forall (d6 : DS),
    forall (MF56 : mf 0 d5 d6),
    forall (hi : Z),
    forall (d7 : DS),
    let c7 : vmc := set_pc (set_pc c5 (u8_pc c5)) (u8_pc (set_pc c5 (u8_pc c5))) in
    forall (MF67 : mf 0 d6 d7),
    forall (LA7 LBL7 : list block),
    forall (HP7 : RHEAP st2 (ac_lb F ++ LA7 ++ LBL7) m7),
    forall (m9 : MEM),
    forall (m10 : MEM),
    let oc : Z := (lo + 256 * hi) mod 16385 in
    forall (MU10 : munch [(pv + 32, pv + 36)] m9 m10),
    forall (WM10 : wmono psegs m9 m10),
    forall (MU79 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m7 m9),
    forall (WM79 : wmono psegs m7 m9),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (OCR : 0 <= oc <= 16384),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (m11 : MEM),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (DI11 : dinv (def_slot_set d7 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED))),
    forall (CUR11 : zs_curwR m11 (nthN slot (pws c7) 0) Startup_kit.z64 Startup_kit.z64 (Z_to_bv 64 (A2 + 16 + zlength (zr_output zr))) (Z_to_bv 64 (oc - zlength (zr_output zr)))),
    forall (OLEN : zlength (zr_output zr) <= oc),
    forall (OBY : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (OUT11 : bytes_at psegs m11 (A2 + 16) (to_bytes (zr_output zr))),
    forall (SO_11 : rw_cells psegs m11 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]),
    forall (PR1011 : presP F (winVP F) m10 m11),
    forall (prc pend pbits : Z),
    forall (EPD : deflatePending14_m ds' = (prc, pend, pbits)),
    let e2 : handle zobj := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} in
    let d8 : DS := sd_h d7 (set_nthN slot (d_h d7) e2) in
    forall (NTH8 : nthN slot (d_h d8) h_empty = e2),
    forall (w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 : word),
    forall (fc12 : bv 32),
    forall (m12 : MEM),
    forall (FRM12 : frm0 fc12),
    forall (PENDR : 0 <= pend < 2 ^ 32),
    forall (BITSR : - 2 ^ 31 <= pbits < 2 ^ 31),
    forall (MC12 : MINVC F d8 st2 m12 c7),
    forall (LP12 : rw_cells psegs m12 (ac_sp F + P_PEND_OFF_r2) [C4 (if prc =? Z_STREAM_ERROR then Startup_kit.z64 else Z_to_bv 64 pend)]),
    forall (LB12 : rw_cells psegs m12 (ac_sp F + P_BITS_OFF_r2) [C4 (if prc =? Z_STREAM_ERROR then Startup_kit.z64 else Z_to_bv 64 pbits)]),
    forall (PR1112 :  presP F (λ a : Z, ac_sp F + P_PEND_OFF_r2 <= a < ac_sp F + P_PEND_OFF_r2 + 4 ∨ ac_sp F + P_BITS_OFF_r2 <= a < ac_sp F + P_BITS_OFF_r2 + 4) m11 m12 ∧ munch [(ac_sp F + P_PEND_OFF_r2, ac_sp F + P_PEND_OFF_r2 + 4); (ac_sp F + P_BITS_OFF_r2, ac_sp F + P_BITS_OFF_r2 + 4); (ac_lo F, ac_sp F)] m11 m12 ∧ wmono psegs m11 m12),
    evt psegs (λ ms' : machine_state, implM psegs ((znote ps_so set_so_ps (s "def_params lvl=" ++ sdecZ (b0 mod 11 - 1) ++ s " st=" ++ sdecZ (b1 mod 5) ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " pend=" ++ udecZ pend ++ s " bits=" ++ sdecZ pbits ++ nl);;; match zr_output zr with | [] => ret () | z0 :: l => zreport ps_so set_so_ps (s "  out") (zr_rc zr) (z0 :: l) end;;; note_msg ps_so set_so_ps (zr_strm zr);;; ret (rc_okZ (zr_rc zr))) d8) st2 (λ (r : Z * DS) (st' : PState) (ms'0 : machine_state), implM psegs (accountD (Z.of_N 4) r.1 r.2) st' (arm_postP librep hp F 4 d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'0) ms') (MS (mkR (Z_to_bv 64 P_U4_RET_PEND) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) w0 w1 w2 (Z_to_bv 64 (nthN slot (pws c7) 0)) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 prc) g1 g2 g3 g4 g5 g6 g7 (Z_to_bv 64 (b1 mod 5)) (Z_to_bv 64 (b0 mod 11 - 1)) (Z_to_bv 64 oc) (Z_to_bv 64 (Z.of_N 4)) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 255) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 2) (Z_to_bv 64 1) w3 w4 w5 w6) FR2 (ret_pc (Z_to_bv 64 P_U4_RET_PEND)) fc12 None m12 (seg_rom psegs)).
  Proof.
    intros F d st m AOK c scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK V A16 CE ALO AAB AB47 AL AH RM1 RM3 h2 slot hnv z ds st2 FR2 c2 pv SLT lo0 lo1 lo2 j1 j2 A2 Y1 Y4 Y5 b0 b1 d4 c4 m4 LM_4 HN_4 SH2_4 MF04 m5 MU5 WM5 PR05 LA5 LBL5 HP5 e1 d5 m6 MU6 WM6 c5 LA6 LBL6 HP6 pz Az tz INz Z1 Z2 R4z R5z PVP' PVT no m7 MU7 WM7 lo d6 MF56 hi d7 c7 MF67 LA7 LBL7 HP7 m9 m10 oc MU10 WM10 MU79 WM79 PWS7 OCR ds' zr m11 RCR DI11 CUR11 OLEN OBY OUT11 SO_11 PR1011 prc pend pbits EPD e2 d8 NTH8 w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 fc12 m12 FRM12 PENDR BITSR MC12 LP12 LB12 PR1112.
      (* ====           (the     's        help): the tail after deflatePending: note, report, note_msg, the cursor clears,
              the accounting (11-15 D17b/DP/Sp/P_dparams.v l.1020-1180;           /          's DU patterns) ==== *)
      destruct PR1112 as (PR1112 & MU12 & WM12).
      unfold P_PEND_OFF_r2, P_BITS_OFF_r2 in LP12, LB12, PR1112, MU12.
      pose proof (pend_cells4 ds' prc pend pbits EPD) as [PCe BCe]. rewrite PCe in LP12. rewrite BCe in LB12. clear PCe BCe.
      rewrite PWS7 in CUR11 |- *.
      unfold zs_curwR in CUR11. destruct CUR11 as (CNI11 & CAI11 & CNO11 & CAO11).
      pose proof MC12 as (LA12 & LBL12 & errv12 & V12 & REL12 & WF12 & BAND12 & CH12 & SCR12 & HP12 & LR12 & AEF12 & SO12 & PAY12 & CFG12
                          & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & MEMI12 & ST12 & AUX12).
      (* ---- the model's frame facts at d8 ---- *)
      assert (MF08 : mf 6 d d8).
      { assert (MF45 : mf 0 d4 d5) by (eapply hstore_mf0_4; exact MF04).
        assert (MF05 : mf 6 d d5) by (replace 6 with (6 + 0) by reflexivity; eapply mf_trans; [exact MF04| exact MF45| lia| lia]).
        assert (MF07 : mf 6 d d7).
        { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF05| exact MF56| lia| lia]| exact MF67| lia| lia]. }
        replace 6 with (6 + 0) by reflexivity. eapply mf_trans; [exact MF07| eapply hstore_mf0_4; exact MF07| lia| lia]. }
      assert (PC8 : d_pc d8 <= d_fe d8).
      { pose proof (mf_pc _ _ _ MF08) as X1. pose proof (mf_fe _ _ _ MF08) as X2. clear - X1 X2 RM1. lia. }
      assert (OB8 : d_out_bytes d8 + 239 * 3 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF08) as OBX; clear - OBX RM3; lia).
      assert (LVR : -1 <= b0 mod 11 - 1 <= 9) by (pose proof (Z.mod_pos_bound b0 11 ltac:(lia)) as X; clear - X; lia).
      assert (SR5 : 0 <= b1 mod 5 <= 4) by (pose proof (Z.mod_pos_bound b1 5 ltac:(lia)) as X; clear - X; lia).
      (* ==== +0x8cc: back from deflatePending: pend / bits read back ; the note's six register arguments ; jal dsl_note ==== *)
      rewrite (ret_pc_even P_U4_RET_PEND) by (unfold P_U4_RET_PEND; cbn; lia).
      eapply (u4_s8 _ (ac_sp F) pend pbits (Z_to_bv 64 (b0 mod 11 - 1)) (Z_to_bv 64 (b1 mod 5)) (Z_to_bv 64 (zr_rc zr)) m12 FR2 fc12);
        [ clear - CE AL ALO; lia | clear - AAB AB47; lia | exact PENDR | exact BITSR | exact MEMI12 | exact LP12 | exact LB12 | ].
      apply evt_done.
      unfold P_U4_NOTE, P_U4_FMT.
      eapply implMD_bind.
      { eapply (note_siteG_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d8 st2 m12 c7 ZF_def_params_lvl _
                  [PA_i (b0 mod 11 - 1); PA_i (b1 mod 5); PA_i (zr_rc zr); PA_u pend; PA_i pbits] AddrU.a_target_run_19 [] []);
          [ exact AOK | exact MC12 | apply rw_cells_nil17; clear - ALO CE AL AAB AB47; lia | cbn; clear; lia | exact A16
          | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
          | cbn [u64s map app]; apply bytes_at_nil; clear - ALO CE AL AAB AB47; lia
          | vm_compute; reflexivity
          | cbn [args_static_r2 arg_static_r2 app];
            refine (conj _ (conj _ (conj _ (conj _ (conj _ I)))));
            [ li17 LVR | li17 SR5 | li17 RCR
            | split; [exact PENDR| apply sx32_u32_low4; exact PENDR]
            | split; [exact BITSR| apply sx32_i32_low4; exact BITSR] ]
          | apply zline_dparams4; [clear - LVR; lia| clear - SR5; lia| exact RCR| exact PENDR| exact BITSR]
          | vm_compute; reflexivity
          | apply dparams_line4_len
          | apply dparams_line4_bytes
          | unfold zlength; cbn [length Z.of_nat]; clear; lia
          | clear - OB8; lia
          | exact FRM12 ]. }
      cbv beta. intros [] d9 st9 ms13 PO13.
      destruct PO13 as (o0n & o1n & o2n & q0n & q1n & q2n & q3n & q4n & q5n & q6n & q7n & o3n & o4n & o5n & o6n & FR13 & fc13 & m13 & -> & FRM13
                        & Ed9 & MC13 & FRc13 & PR13 & MU13 & WM13).
      cbn [snd] in Ed9. subst d9. cbn [snd] in MC13.
      set (l1 := s"def_params lvl=" ++ _ ++ _).
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply dparams_line4_len).
      pose proof (vnote_d_pcfe4 true l1 d8) as (P9 & F9 & O9 & H9).
      assert (DI9 : dinv (vnote_d_r2 true l1 d8)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [clear - LL1; lia| clear - OB8; lia| exact DI11]. }
      assert (MF09 : mf 7 d (vnote_d_r2 true l1 d8)).
      { replace 7 with (6 + 1) by reflexivity.
        eapply mf_trans; [exact MF08| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [clear - LL1; lia| exact PC8]| lia| lia]. }
      set (d9 := vnote_d_r2 true l1 d8).
      set (c9 := vnote_vmc_f_r2 true l1 c7 (zlength l1) (vnote_emitted_r2 c7 (zlength l1))).
      assert (PWS9 : nthN slot (pws c9) 0 = pv) by (subst c9; rewrite pws_vnote4; exact PWS7).
      assert (NTH9 : nthN slot (d_h d9) h_empty = e2) by (subst d9; rewrite H9; exact NTH8).
      assert (OB9 : d_out_bytes d9 + 239 * 2 < 2^63) by (subst d9; rewrite O9; clear - OB8 LL1; lia).
      assert (PC9 : d_pc d9 <= d_fe d9) by (subst d9; rewrite P9, F9; exact PC8).
      rewrite (ret_pc_even P_U4_RET_NOTE) by (unfold P_U4_RET_NOTE; cbn; lia).
      (* ---- the cells at m13: the stream's avail_out, the statics' sc_out, the output bytes ---- *)
      assert (CAO13 : rw_cells psegs m13 (pv + 32) [C4 (Z_to_bv 64 (oc - zlength (zr_output zr)))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact CAO11| exact MU12| exact WM12| cbn; clear - PVT CE AL ALO; lia]| exact MU13| exact WM13|].
        unfold noteW_G_r2; cbn; unfold P_V_OFF; clear - Z1 Z2 R5z PVP' PVT CE AL ALO; lia. }
      assert (SO13 : rw_cells psegs m13 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { assert (SA : AddrU.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 24 <= AddrU.img_hi) by (unfold PDSL_STATICS; lia).
        eapply rw_cells_transport; [eapply rw_cells_transport; [exact SO_11| exact MU12| exact WM12| cbn; clear - SA CE AL ALO; lia]| exact MU13| exact WM13|].
        unfold noteW_G_r2; cbn; unfold P_V_OFF, PDSL_STATICS; clear - CE AL ALO; lia. }
      assert (OUT13 : bytes_at psegs m13 (A2 + 16) (to_bytes (zr_output zr))).
      { pose proof OLEN as OL'. cbv beta delta [ZIface.zlength Prelim.zlength] in OL'.
        eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT11| exact MU12|]| exact MU13|].
        all: try unfold noteW_G_r2; rewrite to_bytes_length; cbn [disjoint_from fst snd]; try unfold P_V_OFF;
             clear - Y1 Y4 Y5 OL' OCR CE AL ALO; lia. }
      (* ---- the stream's block apart from the caller's blocks; the window W4V from m5 to m13 ---- *)
      pose proof (heap_not_client4 F st2 LA6 LBL6 m6 (pz, Az, tz) HP6 INz) as NLB. cbn [blk_addr blk_size fst snd] in NLB.
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned (wz hnv)))]).
      { eapply rw_cells_transport; [exact HN_4| exact MU5| exact WM5| cbn; clear; lia]. }
      assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_4| exact MU5| exact WM5| cbn; clear; lia]).
      assert (LM_5 : rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]).
      { eapply rw_cells_transport; [exact LM_4| exact MU5| exact WM5| cbn; clear; lia]. }
      assert (PR56V : presP F (W4V F) m5 m6).
      { eapply (presP_stackwin4 F st2 (LA5 ++ LBL5) m5 m6 (W4V F)); [exact HP5| exact AOK| | exact MU6| exact WM6].
        constructor; [split; [cbn [fst snd]; clear; lia| cbn [fst snd]; intros a Ha; left; unfold winVP, P_V_OFF; clear - Ha; lia]| constructor]. }
      assert (PR67V : presP F (W4V F) m6 m7).
      { eapply (presP_outside4 F m6 m7 (W4V F) Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MU7| exact WM7].
        repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
      assert (PR79V : presP F (W4V F) m7 m9).
      { eapply (presP_stackwin4 F st2 (LA7 ++ LBL7) m7 m9 (W4V F)); [exact HP7| exact AOK| | exact MU79| exact WM79].
        constructor; [split; [cbn [fst snd]; clear; lia| cbn [fst snd]; intros a Ha; left; unfold winVP, P_V_OFF; clear - Ha; lia]| constructor]. }
      assert (PR910V : presP F (W4V F) m9 m10).
      { eapply (presP_outside4 F m9 m10 (W4V F) Az (Az + tz)); [exact AOK| exact NLB| exact R4z| exact R5z| | exact MU10| exact WM10].
        repeat constructor; cbn [fst snd]; clear - Z1 Z2; lia. }
      assert (PR513 : presP F (W4V F) m5 m13).
      { eapply presP_trans; [exact PR56V|]. eapply presP_trans; [exact PR67V|]. eapply presP_trans; [exact PR79V|].
        eapply presP_trans; [exact PR910V|]. eapply presP_trans; [eapply presP_weakenO; [| exact PR1011]; intros a X; left; exact X|].
        eapply presP_trans; [eapply presP_weakenO; [| exact PR1112]; intros a [X|X]; right; [left| right]; clear - X; lia|].
        eapply presP_weakenO; [| exact PR13]; intros a X; left; exact X. }
      pose proof MC13 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI13 & _ & _).
      pose proof OLEN as OL13. cbv beta delta [ZIface.zlength Prelim.zlength] in OL13.
      (* ==== +0x8f0: back from the note: avail_out < oc (output) -> the report | else straight to +0x914 ==== *)
      apply implM_prefix'.
      eapply (u4_s9 _ (ac_sp F) pv oc (oc - zlength (zr_output zr)) (A2 + 16) (Z_to_bv 64 (zr_rc zr)) m13 FR13 fc13);
        [ clear - CE AL ALO; lia | clear - AAB AB47; lia | cbv beta delta [ZIface.zlength Prelim.zlength]; clear - OL13 OCR; lia
        | clear - OCR; lia | clear - Y1 Y4 AH; lia | exact PVP' | clear - PVT AH; lia | exact MEMI13 | exact CAO13 | exact SO13
        | intros GE | intros LT ].
      + (* ===== oc <= avail_out: no output, no report ===== *)
        destruct (zr_output zr) as [|ob0 obs] eqn:EOUT;
          [| exfalso; cbv beta delta [ZIface.zlength Prelim.zlength] in GE; cbn [length] in GE; rewrite Nat2Z.inj_succ in GE; clear - GE; lia].
        apply evt_done. apply implMD_ret_bind17. apply implM_prefix'.
        eapply (u4_tail_msg F d m m5 m12 slot zr ds' hnv pv pend pbits 7 Az tz scr sc2 sc3 h2 lo1 _ j1 j2 d9 st9 m13 c9);
          [ exact AOK | exact NOK | exact NLE | exact NSK | exact SLT | exact RCR | exact PVP' | exact PVT | exact Z1 | exact Z2 | exact R4z
          | exact R5z | exact NLB | exact SB0 | exact SB0b | exact SB0c | exact PR05 | exact HN5 | exact SH2_5 | exact LM_5 | exact LP12
          | exact LB12 | exact PR513 | exact PR13 | exact MC13 | exact DI9 | exact MF09 | clear; lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia
          | exact PC9 | clear - OB9; lia | exact NTH9 | exact PWS9 | exact FRM13 ].
      + (* ===== avail_out < oc: output, dsl_report(V, "  out", rc, sc_out, oc - avail_out) ===== *)
        destruct (zr_output zr) as [|ob0 obs] eqn:EOUT;
          [exfalso; cbv beta delta [ZIface.zlength Prelim.zlength] in LT; cbn [length Z.of_nat] in LT; clear - LT; lia|].
        replace (oc - (oc - zlength (ob0 :: obs))) with (zlength (ob0 :: obs)) by (clear; lia).
        apply evt_done. unfold P_U4_REPORT, P_U4_OUT.
        eapply implMD_bind.
        { eapply (report_siteGP_r2 librep hp LR_FRAME LR_VM TW F (ac_sp F) d9 st9 m13 c9 (s"  out") (ob0 :: obs) AddrU.a_target_run_20
                    (A2 + 16) (zr_rc zr) []);
            [ exact AOK | exact MC13 | apply rw_cells_nil17; clear - ALO CE AL AAB AB47; lia | cbn; clear; lia | exact A16
            | unfold P_VNOTE_DEPTH_r2; clear - ALO; lia
            | vm_compute; reflexivity
            | cbn; clear; lia
            | exact RCR
            | exact OBY | exact OUT13 | clear - Y1; lia
            | cbv beta delta [ZIface.zlength Prelim.zlength]; clear - Y1 Y4 AH OL13 OCR; lia
            | clear - OB9; lia
            | exact FRM13 ]. }
        cbv beta. intros [] d10 st10 ms14 PO14.
        destruct PO14 as (o0r & o1r & o2r & q0r & q1r & q2r & q3r & q4r & q5r & q6r & q7r & o3r & o4r & o5r & o6r & FR14 & fc14 & m14 & -> & FRM14
                          & Ed10 & MC14 & FRc14 & PR14 & MU14 & WM14).
        cbn [snd] in Ed10. subst d10. cbn [snd] in MC14.
        set (l2 := firstn 239 (report_line (s"  out") (zr_rc zr) (ob0 :: obs))).
        assert (LL2 : zlength l2 <= 239) by (subst l2; cbv beta delta [ZIface.zlength Prelim.zlength]; rewrite length_firstn; clear; lia).
        pose proof (vnote_d_pcfe4 true l2 d9) as (P10 & F10 & O10 & H10).
        assert (DI10 : dinv (vnote_d_r2 true l2 d9)).
        { apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_dinv; [exact LL2| clear - OB9; lia| exact DI9]. }
        assert (MF010 : mf 8 d (vnote_d_r2 true l2 d9)).
        { replace 8 with (7 + 1) by reflexivity.
          eapply mf_trans; [exact MF09| apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_model.vnote_d_mf; [exact LL2| exact PC9]| lia| lia]. }
        set (d10 := vnote_d_r2 true l2 d9).
        set (c10 := vnote_vmc_f_r2 true l2 c9 (zlength l2) (vnote_emitted_r2 c9 (zlength l2))).
        assert (PWS10 : nthN slot (pws c10) 0 = pv) by (subst c10; rewrite pws_vnote4; exact PWS9).
        assert (NTH10 : nthN slot (d_h d10) h_empty = e2) by (subst d10; rewrite H10; exact NTH9).
        assert (OB10 : d_out_bytes d10 + 239 < 2^63).
        { (* LL2's zlength is at list DslBytes.byte, O10's at list Z: unfold byte so lia sees one atom *)
          subst d10. rewrite O10. clear - OB9 LL2. clearbody l2 d9. cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in *. lia. }
        assert (PC10 : d_pc d10 <= d_fe d10) by (subst d10; rewrite P10, F10; exact PC9).
        assert (PR12_14 : presP F (winVP F) m12 m14) by (eapply presP_trans; [exact PR13| exact PR14]).
        rewrite (ret_pc_even P_U4_MSG) by (unfold P_U4_MSG; cbn; lia).
        apply implM_prefix'.
        eapply (u4_tail_msg F d m m5 m12 slot zr ds' hnv pv pend pbits 8 Az tz scr sc2 sc3 h2 lo1 _ j1 j2 d10 st10 m14 c10);
          [ exact AOK | exact NOK | exact NLE | exact NSK | exact SLT | exact RCR | exact PVP' | exact PVT | exact Z1 | exact Z2 | exact R4z
          | exact R5z | exact NLB | exact SB0 | exact SB0b | exact SB0c | exact PR05 | exact HN5 | exact SH2_5 | exact LM_5 | exact LP12
          | exact LB12 | eapply presP_trans; [exact PR513| eapply presP_weakenO; [| exact PR14]; intros a X; left; exact X] | exact PR12_14 | exact MC14 | exact DI10 | exact MF010 | clear; lia | unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia
          | exact PC10 | clear - OB10; lia | exact NTH10 | exact PWS10 | exact FRM14 ].
  Qed.

  (** the arm at the P form (sites/du/ArmBudP_r2.arm_stmtPxP: the x form with bud_pre LAST; 11-15 package D17b/DU/Sp/A4.v:
      params_U at ArmBudU.arm_stmtUxP 4), lifted below by ArmBudP_r2.arm_stmtPxB_ofP *)
  Theorem U_A04_core : arm_stmtPxP zstepD zkill_def zkill_inf zser_def zser_inf librep hp 4%N.
  Proof.
    unfold arm_stmtPxP.
    intros F d st ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 FR fc m
           AOK [c MI] PSCR DI ROOM NOK NLE NSK NB0 -> -> -> FRM EK BPRE.
    (* ---- open the invariant and the scratch bands ---- *)
    pose proof MI as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. unfold ARM_TICKS_MAX in RM2.
    destruct PSCR as ((scr & SB0) & (sc2 & SB0b) & (sc3 & SB0c) & (hl & SB1) & (loc & SB2)).
    (* ---- the model: split off the accounting; the arm's own step is op_def_params ---- *)
    apply implMD_bind_cps.
    change (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) 4%N d) with (zstepD 4%N d).
    rewrite Z4. unfold ZArmsGen.op_def_params_r2.
    unfold arm_regsP. rewrite <- P_U4_ENTRY_arm. unfold wz in *.
    (* ---- the line band at m as [C8 hn | CB 232] (hn = SPF + 264) ---- *)
    unfold P_S_OFF in SB1.
    pose proof (rw_cells_split_CB psegs m (ac_sp F + 264) [] 240 hl [] [8; 232]%nat SB1 ltac:(reflexivity)) as SBs.
    cbn [mk_CB_cells app] in SBs.
    lazymatch type of SBs with rw_cells _ _ _ (CB 8 ?b :: CB 232 ?cc :: _) => set (h1 := b) in SBs; set (h2 := cc) in SBs end.
    pose proof (rw_cells_cb_words m (ac_sp F + 264) [] 1 h1 [CB 232 h2] SBs) as SBw.
    cbn [zcells zjunks app map firstn skipn] in SBw. clear SBs.
    set (w264 := zjunk _) in SBw.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SBw) as [HN0 SH2]. cbn [cells_size csize Nat.add] in SH2. change (Z.of_nat 8) with 8 in SH2.
    replace (ac_sp F + 264 + 8) with (ac_sp F + 272) in SH2 by lia. clear SBw.
    (* ==== +0x780: hn := 0 ; want_def(V, &hn) ==== *)
    apply implM_prefix'. eapply (u4_s0 _ (ac_sp F) (Z_to_bv 64 w264) m FR fc); [lia| lia| clear -A16; Z.div_mod_to_equations; lia| exact MEMI| exact HN0|].
    intros m1 MU1 WM1 MI1 HN1. apply evt_done.
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    assert (BAND1 : PCONSTS_any F m1).
    { eapply pconsts_transport; [exact BAND| exact MU1| exact WM1| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
    assert (V1 : VAT psegs m1 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold P_V_OFF; try unfold VSIZE; cbn; lia]. }
    assert (MC1 : MINVC F d st m1 c).
    { eapply (minvc_reframe_r2 LR_FRAME LR_VM F d d st m m1 _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact BAND1| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
      all: unfold zlength in *; lia. }
    assert (PR01 : presP F (W4 F) m m1).
    { eapply (presP_armW4 F st (LA ++ LBL) m m1); [exact HP| exact AOK| exact MU1| exact WM1|].
      repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
    assert (SH2_1 : rw_cells psegs m1 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2| exact MU1| exact WM1| cbn; lia]).
    assert (SB2_1 : rw_cells psegs m1 (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).
    { unfold P_LOCALS_OFF in *. eapply rw_cells_transport; [exact SB2| exact MU1| exact WM1| cbn; lia]. }
    (* ==== want_def(V, &hn = SPF + 264) (the shared site, sp = SPF) ==== *)
    pose proof MC1 as (LA1 & LBL1 & errv1 & V1' & REL1 & WF1 & BAND1' & CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31 & ERR1 & UP1 & UR1 & MEMI1 & ST1' & AUX1).
    eapply implMD_bind.
    { apply BlkSite.want_def_site_blk_pre; [exact BPRE|].
      pose proof want_def_site_stmtO_r2 as WDs. unfold want_def_site_stmtO_r2_stmt, want_def_mP_r2, P_V_OFF in WDs.
      eapply (WDs F d st m1 c LA1 LBL1 errv1 (ac_sp F + 264));
        first [ exact AOK| exact V1'| exact REL1| exact WF1| exact BAND1'| exact CH1| exact SCR1| exact HP1| exact LR1| exact AEF1| exact SO1| exact PAY1| exact CFG1
              | exact IB11| exact IB21| exact IB31| exact ERR1| exact UP1| exact UR1| exact MEMI1| exact AUX1| exact ST1'| exact DI| exact RM1
              | (unfold ZD_TICKS_P_r2; lia)| lia| (right; split; [unfold P_WDHN_OFF_r2; reflexivity| eexists; exact HN1])| exact FRM| idtac]. }
    cbv beta. intros w d2 st2 ms2 [PO2 [KD2 WK2]].
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2 & PR12 & DI2 & MF2 & HNC & WRES).
    rewrite (ret_pc_even P_U4_RET_WD) by (unfold P_U4_RET_WD; cbn; lia).
    destruct (HNC ltac:(lia)) as (hw & HN2 & HWE). clear HNC.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    pose proof (bv_unsigned_in_range 64 hw) as HWR. unfold bv_modulus in HWR. change (2 ^ Z.of_N 64) with (2^64) in HWR.
    assert (HN2' : rw_cells psegs m2 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (rewrite MState.Z_to_bv_bv_unsigned; exact HN2).
    (* ---- the relation at m2, opened; the operand-read facts ---- *)
    pose proof MC2 as (LA2 & LBL2 & errv2 & V2 & REL2 & WF2 & BAND2 & CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2 & UP2 & UR2 & MEMI2 & ST2 & AUX2).
    pose proof (u8_pre_ofA hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & _).
    assert (PB2 : u8ro psegs m2 (mv_prog c2) (to_bytes (d_prog d2))) by (rewrite F1; unfold u8ro; exact PAY2).
    (* the stack cells at m2: the line band's rest and the locals band (want_def wrote V and the hn word only) *)
    assert (SH2_2 : rw_cells psegs m2 (ac_sp F + 272) [CB 232 h2]).
    { eapply (rw_cells_presP_keepO F (hnWinO_r2 F (ac_sp F + 264)) m1 m2); [exact SH2_1| exact PR12| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in *; cbn in Ha; lia. }
    assert (SB2_2 : rw_cells psegs m2 (ac_sp F + 1152) [CB 56 loc]).
    { unfold P_LOCALS_OFF in SB2_1. eapply (rw_cells_presP_keepO F (hnWinO_r2 F (ac_sp F + 264)) m1 m2); [exact SB2_1| exact PR12| lia| cbn; lia|].
      intros a Ha [X|[_ X]]; unfold winVP, P_V_OFF in *; cbn in Ha; lia. }
    (* the locals band at m2 as [C4 j0 | C4 j1; CB 40; C4 j2 | C4 j3] (pend at +1152, bits at +1204) *)
    pose proof (rw_cells_split_CB psegs m2 (ac_sp F + 1152) [] 56 loc [] [8; 40; 8]%nat SB2_2 ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (CB 8 ?a :: CB 40 ?b :: CB 8 ?cc :: _) => set (lo0 := a) in LS; set (lo1 := b) in LS; set (lo2 := cc) in LS end.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 1152) [] 1 lo0 [CB 40 lo1; CB 8 lo2] LS) as LS1.
    cbn [zcells zjunks app map firstn skipn] in LS1. clear LS.
    pose proof (rw_cells_cb_words m2 (ac_sp F + 1152) [C8 _; CB 40 lo1] 1 lo2 [] LS1) as LS2.
    cbn [zcells zjunks app map firstn skipn] in LS2. clear LS1.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 1152) [] _ _ LS2) as LS3. cbn [app] in LS3. clear LS2.
    pose proof (rw_cells_c8_c4O m2 (ac_sp F + 1152) [_; _; CB 40 lo1] _ [] LS3) as LS4. cbn [app] in LS4. clear LS3.
    lazymatch type of LS4 with rw_cells _ _ _ [C4 ?a; C4 ?b; CB 40 _; C4 ?cc; C4 ?dd] =>
      set (j0 := a) in LS4; set (j1 := b) in LS4; set (j2 := cc) in LS4; set (j3 := dd) in LS4 end.
    pose proof (proj1 (rw_cells_app psegs m2 _ [C4 j0] _) LS4) as [L0 Lr]. cbn [cells_size csize Nat.add] in Lr. change (Z.of_nat 4) with 4 in Lr.
    pose proof (proj1 (rw_cells_app psegs m2 _ [C4 j1; CB 40 lo1; C4 j2] [C4 j3]) Lr) as [LM L3]. cbn [cells_size csize Nat.add] in L3. change (Z.of_nat 48) with 48 in L3.
    replace (ac_sp F + 1152 + 4) with (ac_sp F + 1156) in LM, L3 by lia.
    replace (ac_sp F + 1156 + 48) with (ac_sp F + 1204) in L3 by lia.
    clear LS4 Lr.
    (* the statics' sc_out cell at m2 (the scratch layer: sc_out = A2 + 16, an arena payload, never NULL) *)
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & jj1 & jj2 & jj3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC) as [_ SCC2']. cbn [cells_size csize Nat.add] in SCC2'.
    pose proof (proj1 (rw_cells_app psegs _ _ [_] _) SCC2') as [SO16 _]. cbn [cells_size csize Nat.add] in SO16.
    change (Z.of_nat 8) with 8 in SO16. replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SO16 by lia. clear SCC2'.
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    (* ==== the model's reads: lv <- dsl_choice 11 ;; stc <- dsl_choice 5 ;; t <- zget ==== *)
    eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d2 c2 REL2 DI2) as S1.
    unfold choiceD. destruct (u8D d2) as [b0 d3] eqn:EU3. cbn [fst snd N.eqb] in S1 |- *.
    destruct S1 as (UB0 & REL3 & DI3 & MF23 & EA3 & EH3 & ET3 & EB3 & EP3 & EC3 & ES3 & EAN3 & EO3).
    eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|].
    pose proof (u8_step hp (ac_pay F) (ac_cfg F) d3 (set_pc c2 (u8_pc c2)) REL3 DI3) as S2.
    unfold choiceD. destruct (u8D d3) as [b1 d4] eqn:EU4. cbn [fst snd N.eqb] in S2 |- *.
    destruct S2 as (UB1 & REL4 & DI4 & MF34 & EA4 & EH4 & ET4 & EB4 & EP4 & EC4 & ES4 & EAN4 & EO4).
    unfold DslPrimD.tget. apply implMD_pure_bind. cbn [fst snd].
    (* ==== +0x790 .. +0x7a8: s0 := s ; the two dsl_u8 calls (U_u8.dsl_u8_spec, built) ==== *)
    apply implM_prefix'.
    eapply (u4_s1 _ (ac_sp F) m2 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    unfold P_V_OFF in V2, PRE2.
    eapply evt_cut.
    { eapply (dsl_u8_spec (ac_sp F + 504) c2 (to_bytes (d_prog d2)) m2 FR2 fc2); [exact V2| exact PB2| exact MEMI2| exact PRE2]. }
    intros ms3 (y11 & y12 & y13 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite (ret_pc_even P_U4_RET_U8A) by (unfold P_U4_RET_U8A; cbn; lia).
    eapply (u4_s2 _ (ac_sp F) m3 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
    eapply evt_cut.
    { eapply (dsl_u8_spec (ac_sp F + 504) (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2)) m3 FR2 fc2);
        [exact V3| exact PB3| exact MI3| apply u8_pre_next; exact PRE2]. }
    intros ms4 (y11' & y12' & y13' & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4).
    rewrite (ret_pc_even P_U4_RET_U8B) by (unfold P_U4_RET_U8B; cbn; lia).
    set (c4 := set_pc (set_pc c2 (u8_pc c2)) (u8_pc (set_pc c2 (u8_pc c2)))) in *.
    assert (MU24 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m2 m4) by (eapply munch_trans; [exact MU3| exact MU4]).
    assert (WM24 : wmono psegs m2 m4) by (eapply wmono_trans; [exact WM3| exact WM4]).
    assert (L0_4 : rw_cells psegs m4 (ac_sp F + 1152) [C4 j0]) by (eapply rw_cells_transport; [exact L0| exact MU24| exact WM24| cbn; lia]).
    assert (LM_4 : rw_cells psegs m4 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by (eapply rw_cells_transport; [exact LM| exact MU24| exact WM24| cbn; lia]).
    assert (L3_4 : rw_cells psegs m4 (ac_sp F + 1204) [C4 j3]) by (eapply rw_cells_transport; [exact L3| exact MU24| exact WM24| cbn; lia]).
    assert (SO_4 : rw_cells psegs m4 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SO16| exact MU24| exact WM24| cbn; lia]. }
    assert (HN_4 : rw_cells psegs m4 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (eapply rw_cells_transport; [exact HN2'| exact MU24| exact WM24| cbn; lia]).
    assert (SH2_4 : rw_cells psegs m4 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_2| exact MU24| exact WM24| cbn; lia]).
    assert (MF04 : mf 6 d d4).
    { replace 6 with (6 + 0 + 0) by reflexivity. eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF23| lia| lia]| exact MF34| lia| lia]. }
    assert (PR02 : presP F (W4 F) m m2).
    { eapply presP_trans; [exact PR01|]. eapply presP_weakenO; [| exact PR12].
      intros a [X|[_ X]]; unfold winVP, W4, P_V_OFF, P_S_OFF, P_SAVES_OFF in *; lia. }
    (* the relation after the two local stores, for both branches of the NULL tests *)
    assert (REFR5 : forall m5, munch [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)] m4 m5 -> wmono psegs m4 m5 ->
              mem_inv psegs m5 -> MINVC F d4 st2 m5 c4 /\ presP F (W4 F) m m5 /\ VAT psegs m5 (ac_sp F + P_V_OFF) c4).
    { intros m5 MU5 WM5 MI5.
      assert (MU25 : munch ([(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] ++ [(ac_sp F + 1152, ac_sp F + 1156); (ac_sp F + 1204, ac_sp F + 1208)]) m2 m5).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU24]| eapply munch_weaken; [| exact MU5]];
          unfold sub_fp; intros x Ox; cbn [outside app] in Ox |- *; destruct Ox as (O1 & O2 & O3 & _); repeat split; assumption. }
      assert (WM25 : wmono psegs m2 m5) by (eapply wmono_trans; [exact WM24| exact WM5]).
      assert (ST5 : stk psegs m5 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST2| exact MU25| exact WM25| cbn; lia]).
      assert (BAND5 : PCONSTS_any F m5).
      { eapply pconsts_transport; [exact BAND2| exact MU25| exact WM25| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) c4).
      { unfold VAT in *. unfold P_V_OFF. eapply rw_cells_transport; [exact V4| exact MU5| exact WM5| rewrite vcells_size; try unfold VSIZE; cbn; lia]. }
      assert (MC5 : MINVC F d4 st2 m5 c4).
      { eapply (minvc_step1240 F d2 d4 st2 m2 m5 _ c2 c4);
          try first [exact AOK| exact MC2| exact BAND5| exact MU25| exact WM25| exact MI5| exact ST5| exact V5| exact REL4| exact (di_wf _ DI4)| reflexivity].
        all: try congruence.
        all: unfold P_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia. }
      assert (PR25 : presP F (W4 F) m2 m5).
      { eapply (presP_armW4 F st2 (LA2 ++ LBL2) m2 m5); [exact HP2| exact AOK| exact MU25| exact WM25|].
        repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
      split; [exact MC5| split; [eapply presP_trans; [exact PR02| exact PR25]| exact V5]]. }
    (* ==== +0x7a8: pend := 0 ; bits := 0 ; s10 := 2 ; the NULL tests ==== *)
    eapply (u4_s3 _ (ac_sp F) pv (A2 + 16) (bv_unsigned hw) j0 j3 m4 FR2 fc2);
      [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | exact PVR | clear - Y1 Y4 AH; lia | exact HWR
      | exact MI4 | exact L0_4 | exact L3_4 | exact SO_4 | exact HN_4 | | ].
    - (* ===== want_def gave NULL (sc_out is never NULL): DSL_SKIP ===== *)
      intros m5 z10 z18 [PV0|SO0]; [| exfalso; clear - SO0 Y1; lia].
      intros MU5 WM5 MI5 L0' L3'. apply evt_done.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      cbv beta iota zeta. apply implMD_ret. apply evt_done. cbn [fst snd].
      destruct (REFR5 m5 MU5 WM5 MI5) as (MC5 & PR05 & V5).
      assert (HN5 : rw_cells psegs m5 (ac_sp F + 264) [C8 (Z_to_bv 64 (bv_unsigned hw))]) by (eapply rw_cells_transport; [exact HN_4| exact MU5| exact WM5| cbn; lia]).
      assert (SH2_5 : rw_cells psegs m5 (ac_sp F + 272) [CB 232 h2]) by (eapply rw_cells_transport; [exact SH2_4| exact MU5| exact WM5| cbn; lia]).
      assert (LM_5 : rw_cells psegs m5 (ac_sp F + 1156) [C4 j1; CB 40 lo1; C4 j2]) by (eapply rw_cells_transport; [exact LM_4| exact MU5| exact WM5| cbn; lia]).
      pose proof (pscratch_W4 F m m5 scr sc2 sc3 AOK SB0 SB0b SB0c PR05 (hn_band8 F m5 _ h2 HN5 SH2_5)
                    (loc_band_of_parts F m5 _ _ _ _ lo1 L0' LM_5 L3')) as PSCR5.
      assert (PRA5 : presP F (winArmP F) m m5) by (eapply presP_weakenO; [exact (W4_arm F)| exact PR05]).
      assert (AF4 : arm_frame d d4) by (eapply mf_arm_frame; [exact MF04| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      pose proof (acct_post_generic_r2 LR_FRAME LR_VM F 4%N d d4 m m5 st2 c4 DSL_SKIP) as TL.
      unfold acct_goal, arm_regsP, P_TAIL_GENERIC, wz in TL.
      eapply TL. unfold acct_pre, DSL_SKIP.
      refine (conj AOK (conj NOK (conj NLE (conj NSK (conj _ (conj _ (conj MC5 (conj PSCR5 (conj PRA5 (conj DI4 (conj AF4 FRM2))))))))))); [lia| cbn; lia].
    - (* ===== the stream at pv: the main path ===== *)
      intros m5 PNZ SNZ MU5 WM5 MI5 L0' L3'.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; apply PNZ; exact WRES].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      cbv beta iota in HWE. subst hw.
      destruct (REFR5 m5 MU5 WM5 MI5) as (MC5 & PR05 & V5).
      apply evt_done. cbv beta iota zeta.
      assert (TOK : zt_out_ok (d_t d4) = true) by (rewrite ET4, ET3; exact T2).
      rewrite TOK. cbn [negb].
      assert (NTH4 : nthN slot (d_h d4) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite EH4, EH3; exact NTH).
      assert (PWS4 : nthN slot (pws c4) 0 = pv) by exact PWSL.
      pose proof MC5 as (LA5 & LBL5 & errv5 & V5' & REL5 & WF5 & BAND5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5 & UP5 & UR5 & MEMI5 & ST5 & AUX5).
      assert (HL4 : length (d_h d4) = 16%nat) by exact (vw_h_len _ (di_wf _ DI4)).
      (* the first hstore (n | DEF_USED) on the model side *)
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e1 := {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}) in *.
      set (d5 := sd_h d4 (set_nthN slot (d_h d4) e1)) in *.
      (* ==== dsl_hset(V, K_DEF, s, s, hn | DEF_USED) (the DU site) ==== *)
      rewrite (unsigned_lit hnv HNR).
      assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d4) h_empty) = h_kind e1 -> nthN j (pws c4) 0 <> pv).
      { intros j Hj Hk. rewrite <- PWS4.
        apply (LR_WORDS_APART m5 d4 (pws c4) LA5 LBL5 j slot LR5); [lia| exact SLT| lia| | rewrite NTH4; discriminate].
        assert (INj : In (nthN j (d_h d4) h_empty) (d_h d4)) by (rewrite nthN_nth; apply nth_In; lia).
        destruct (LR_KINDS m5 d4 (pws c4) LA5 LBL5 _ LR5 INj) as (KD & _).
        destruct (proj1 KD Hk) as (z' & ds' & E). rewrite E. discriminate. }
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (hset_siteA_r2 (ac_pay F) (ac_cfg F) d4 c4 slot e1 (ac_sp F + 504) pv (Z.lor hnv 256) m5 FR2 fc2);
          [ unfold P_V_OFF in V5; exact V5 | exact REL4 | exact (di_wf _ DI4)
          | exact (proj1 (u8_pre_next _ _ _ (u8_pre_next _ _ _ PRE2)))
          | clear -A16; Z.div_mod_to_equations; lia | lia | unfold VSIZE; lia | exact MI5
          | exact SLT | exact PWS4 | rewrite NTH4; reflexivity | exact FIRST | reflexivity
          | apply LR_HP_SOME; lia | lia | apply lor256_u64_4; lia | cbn; unfold K_DEF; lia ]. }
      intros ms6 (y5 & y6 & y7 & y10 & y15 & y16 & y17 & m6 & -> & MU6 & WM6 & MI6 & V6 & REL6 & WFC6 & PWS6).
      set (c5 := VmCells.set_h c4 (set_nth (N.to_nat slot) (mv_h c4) (h_kind e1, pv, Z.lor hnv 256))) in *.
      assert (PWS5 : nthN slot (pws c5) 0 = pv) by (rewrite PWS6; exact PWS4).
      (* ---- the relation at m6: V's table re-filed; the new D-state's library representation at m5 (LR_DEF_HN_SET) ---- *)
      assert (LR6' : librep m5 d5 (pws c5) LA5 LBL5).
      { rewrite PWS6. pose proof (LR_DEF_HN_SET m5 d4 (pws c4) LA5 LBL5 slot z ds hnv st2 (ac_lb F) LR5 HP5 (proj2 (di_ids _ DI4)) SLT NTH4) as X.
        unfold def_slot_set in X. exact X. }
      assert (DI5 : dinv d5).
      { unfold d5, e1. apply hstore_dinv; [exact DI4| reflexivity| unfold K_DEF; lia| unfold DEF_USED; apply lor256_u64_4; lia]. }
      assert (BAND6 : PCONSTS_any F m6).
      { eapply pconsts_transport; [exact BAND5| exact MU6| exact WM6| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (ST6 : stk psegs m6 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; lia]).
      assert (MC6 : MINVC F d5 st2 m6 c5).
      { eapply (minvc_reframe_h_r2 LR_FRAME LR_VM F d4 d5 st2 m5 m6 _ c4 c5 LA5 LBL5 errv5);
          try first [exact V5'| exact REL5| exact WF5| exact CH5| exact SCR5| exact HP5| exact LR6'| exact AEF5| exact SO5| exact PAY5| exact CFG5
                    | exact IB15| exact IB25| exact IB35| exact ERR5| exact UP5| exact UR5| exact AUX5| exact AOK| exact BAND6| exact MU6| exact WM6
                    | exact MI6| exact ST6| (unfold P_V_OFF; exact V6)| exact REL6| exact (di_wf _ DI5)| reflexivity].
        all: try (unfold P_LOCALS_OFF; repeat constructor; cbn; lia).
        all: unfold zlength in *; lia. }
      assert (PR56 : presP F (W4 F) m5 m6).
      { eapply (presP_armW4 F st2 (LA5 ++ LBL5) m5 m6); [exact HP5| exact AOK| exact MU6| exact WM6|].
        repeat constructor; cbn [fst snd]; unfold P_S_OFF, P_SAVES_OFF; lia. }
      assert (EDH5 : d_h d5 = set_nthN slot (d_h d4) e1) by (unfold d5; destruct d4; reflexivity).
      assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)).
      { rewrite EDH5, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL4; lia). reflexivity. }
      (* ---- the slot's stream at m6: aligned, outside the image, below SPF; its cursor cells ---- *)
      pose proof MC6 as (LA6 & LBL6 & errv6 & V6' & REL6' & WF6 & BAND6' & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & UP6 & UR6 & MEMI6 & ST6' & AUX6).
      pose proof (LibRepCur_def_align_r2 F d5 st2 m6 c5 slot z ds AOK MC6 SLT HPS5) as AL8. rewrite PWS5 in AL8.
      destruct (LR_ZSTRM m6 d5 (pws c5) LA6 LBL6 slot (ZO_def z ds) LR6 SLT HPS5 eq_refl) as (pz & Az & tz & INz & Z1 & Z2).
      rewrite PWS5 in Z1, Z2.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP6 ltac:(apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INz))
        as (R1z & R2z & R3z & R4z & R5z). cbn in R1z, R2z, R3z, R4z, R5z.
      destruct (LibRepCur_def_cells_r2 F d5 st2 m6 c5 slot z ds AOK MC6 SLT HPS5) as (PVP' & PVT & ni & ai & no & ao & CNI & CAI & CNO & CAO).
      rewrite PWS5 in PVP', PVT, CNI, CAI, CNO, CAO. rewrite Z.add_0_r in CNI.
      (* the statics cell of band A at SPF + 136 (= PDSL_STATICS) and sc_out's cell, at m6 *)
      pose proof BAND6 as (af6 & rp6 & _ & BA6 & _). unfold const_cells in BA6.
      pose proof (proj1 (rw_cells_app psegs _ _ [_; _; _; _; _] _) BA6) as [_ BS6]. cbn [cells_size csize Nat.add] in BS6.
      replace (ac_sp F + P_BAND_OFF + Z.of_nat 40) with (ac_sp F + 136) in BS6 by (unfold P_BAND_OFF; lia).
      assert (SO_6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { unfold PDSL_STATICS in *. eapply rw_cells_transport; [| exact MU6| exact WM6| cbn; lia].
        eapply rw_cells_transport; [exact SO_4| exact MU5| exact WM5| cbn; lia]. }
      (* ==== +0x7e8: back from dsl_hset: the alignment check, level / strategy, the three cursor stores, dsl_u8 #3 ==== *)
      rewrite (ret_pc_even P_U4_RET_HSET) by (unfold P_U4_RET_HSET; cbn; lia).
      pose proof (u8_val_range c2 (to_bytes (d_prog d2))) as BR0. rewrite <- UB0 in BR0.
      pose proof (u8_val_range (set_pc c2 (u8_pc c2)) (to_bytes (d_prog d2))) as BR1. rewrite EP3 in UB1. rewrite <- UB1 in BR1.
      rewrite <- UB0, <- UB1.
      eapply (u4_s4 _ (ac_sp F) pv (A2 + 16) b0 b1 ni ai no m6 FR2 fc2);
        [ lia | lia | clear -A16; Z.div_mod_to_equations; lia | lia | exact AL8 | clear - Z2 R4z ALO AL CE; lia | clear - Y1 Y4 AH; lia
        | clear - Z1 Z2 R5z; lia | exact BR0 | exact BR1 | exact MI6 | exact CNI | exact CAI | exact CNO | exact BS6 | exact SO_6 | ].
      intros m7 z9 z11 z12 w18 w19 -> -> MU7 WM7 MI7 CNI7 CAI7 CNO7.
      (* the relation across the three cursor stores (LibRepCur_def_frame_r2) *)
      assert (CAO7 : rw_cells psegs m7 (pv + 32) [C4 ao]) by (eapply rw_cells_transport; [exact CAO| exact MU7| exact WM7| cbn; lia]).
      assert (MC7 : MINVC F d5 st2 m7 c5).
      { eapply (LibRepCur_def_frame_r2 F d5 st2 m6 m7 c5 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) ao AOK MC6 SLT HPS5);
          [| exact WM7| exact MI7| ].
        - rewrite PWS5. eapply munch_weaken; [| exact MU7]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
          destruct Ox as (O1 & O2 & _). repeat split; lia.
        - rewrite PWS5. unfold zs_curwR. rewrite Z.add_0_r. split; [exact CNI7| split; [exact CAI7| split; [exact CNO7| exact CAO7]]]. }
      (* ==== the model: oc <- dsl_bounded Lz SC_OUT = the u16 by two u8D, mod 16385 ==== *)
      apply evt_done.
      eapply (implMD_run_bind (DslPrimD.dsl_bounded Lz SC_OUT) (boundedD SC_OUT)); [intros st0; apply dsl_bounded_run|].
      pose proof (u8_step hp (ac_pay F) (ac_cfg F) d5 c5 REL6 DI5) as S3.
      unfold boundedD, u16D. destruct (u8D d5) as [lo d6] eqn:EU6. cbn [fst snd] in S3.
      destruct S3 as (ULO & REL7 & DI6 & MF56 & EA6 & EH6 & ET6 & EB6 & EP6 & EC6 & ES6 & EAN6 & EO6).
      pose proof (u8_step hp (ac_pay F) (ac_cfg F) d6 (set_pc c5 (u8_pc c5)) REL7 DI6) as S4.
      destruct (u8D d6) as [hi d7] eqn:EU7. cbn [fst snd] in S4 |- *.
      destruct S4 as (UHI & REL8 & DI7 & MF67 & EA7 & EH7 & ET7 & EB7 & EP7 & EC7 & ES7 & EAN7 & EO7).
      set (c7 := set_pc (set_pc c5 (u8_pc c5)) (u8_pc (set_pc c5 (u8_pc c5)))) in *.
      (* ==== +0x864 .. +0x8b4: dsl_u8 #3, s1 := lo, dsl_u8 #4, the u16 % 16385, avail_out := oc, jal deflateParams ==== *)
      apply implM_prefix'.
      pose proof MC7 as (LA7 & LBL7 & errv7 & V7 & REL7' & WF7 & BAND7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & UP7 & UR7 & MEMI7 & ST7 & AUX7).
      pose proof (u8_pre_ofA hp F d5 st2 m7 c5 LA7 LBL7 AOK V7 REL6 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & PRE7 & _ & _).
      assert (PB7 : u8ro psegs m7 (mv_prog c5) (to_bytes (d_prog d5))) by (pose proof REL6 as (G1 & _); rewrite G1; unfold u8ro; exact PAY7).
      unfold P_V_OFF in V7, PRE7.
      eapply evt_cut.
      { eapply (dsl_u8_spec (ac_sp F + 504) c5 (to_bytes (d_prog d5)) m7 FR2 fc2); [exact V7| exact PB7| exact MEMI7| exact PRE7]. }
      intros ms8 (v11 & v12 & v13 & m8 & -> & MU8 & WM8 & MI8 & V8 & PB8).
      rewrite (ret_pc_even P_U4_RET_U8C) by (unfold P_U4_RET_U8C; cbn; lia).
      eapply (u4_s5 _ (ac_sp F) m8 FR2 fc2); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
      eapply evt_cut.
      { eapply (dsl_u8_spec (ac_sp F + 504) (set_pc c5 (u8_pc c5)) (to_bytes (d_prog d5)) m8 FR2 fc2);
          [exact V8| exact PB8| exact MI8| apply u8_pre_next; exact PRE7]. }
      intros ms9 (v11' & v12' & v13' & m9 & -> & MU9 & WM9 & MI9 & V9 & PB9).
      rewrite (ret_pc_even P_U4_RET_U8D) by (unfold P_U4_RET_U8D; cbn; lia).
      pose proof (u8_val_range c5 (to_bytes (d_prog d5))) as BRL. rewrite <- ULO in BRL.
      pose proof (u8_val_range (set_pc c5 (u8_pc c5)) (to_bytes (d_prog d5))) as BRH. rewrite EP6 in UHI. rewrite <- UHI in BRH.
      rewrite <- ULO, <- UHI.
      assert (CAO9 : rw_cells psegs m9 (pv + 32) [C4 ao]).
      { eapply rw_cells_transport; [| exact MU9| exact WM9| cbn; lia]. eapply rw_cells_transport; [exact CAO7| exact MU8| exact WM8| cbn; lia]. }
      eapply (u4_s6 _ pv lo hi _ _ ao m9 FR2 fc2); [lia| lia| exact BRL| exact BRH| exact MI9| exact CAO9| ].
      intros m10 w20 Ew20 MU10 WM10 MI10 CAO10.
      (* ---- the relation at m10: V's pc word twice (m7 -> m9), then the avail_out cursor (m9 -> m10) ---- *)
      assert (MU79 : munch [(ac_sp F + 504 + 16, ac_sp F + 504 + 24)] m7 m9) by (eapply munch_trans; [exact MU8| exact MU9]).
      assert (WM79 : wmono psegs m7 m9) by (eapply wmono_trans; [exact WM8| exact WM9]).
      assert (BAND9 : PCONSTS_any F m9).
      { eapply pconsts_transport; [exact BAND7| exact MU79| exact WM79| | |]; unfold P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF; cbn; lia. }
      assert (ST9 : stk psegs m9 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST7| exact MU79| exact WM79| cbn; lia]).
      assert (MC9 : MINVC F d7 st2 m9 c7).
      { eapply (minvc_step1240 F d5 d7 st2 m7 m9 _ c5 c7);
          try first [exact AOK| exact MC7| exact BAND9| exact MU79| exact WM79| exact MI9| exact ST9| (unfold P_V_OFF; exact V9)
                    | exact REL8| exact (di_wf _ DI7)| reflexivity].
        all: try congruence.
        all: unfold P_fr_lib.wbelow, P_SAVES_OFF; repeat constructor; cbn; lia. }
      assert (HPS7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_def z ds)) by (rewrite EH7, EH6; exact HPS5).
      assert (PWS7 : nthN slot (pws c7) 0 = pv) by exact PWS5.
      assert (CNI10 : rw_cells psegs m10 pv [C8 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CNI7| exact MU79| exact WM79| cbn; lia]. }
      assert (CAI10 : rw_cells psegs m10 (pv + 8) [C4 (Z_to_bv 64 0)]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CAI7| exact MU79| exact WM79| cbn; lia]. }
      assert (CNO10 : rw_cells psegs m10 (pv + 24) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; lia]. eapply rw_cells_transport; [exact CNO7| exact MU79| exact WM79| cbn; lia]. }
      assert (MC10 : MINVC F d7 st2 m10 c7).
      { eapply (LibRepCur_def_frame_r2 F d7 st2 m9 m10 c7 slot z ds (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 (A2 + 16)) w20 AOK MC9 SLT HPS7);
          [| exact WM10| exact MI10| ].
        - rewrite PWS7. eapply munch_weaken; [| exact MU10]. unfold sub_fp, cur_ivlsR. intros x Ox. cbn [outside] in Ox |- *.
          destruct Ox as (O1 & O2 & _). repeat split; lia.
        - rewrite PWS7. unfold zs_curwR. rewrite Z.add_0_r. split; [exact CNI10| split; [exact CAI10| split; [exact CNO10| exact CAO10]]]. }
      (* ---- the model's level / strategy / out_cap are the machine's (choiceD 11 / 5, boundedD 16384) ---- *)
      assert (LV : -1 + Z.of_N (Z.to_N b0 mod 11) = b0 mod 11 - 1) by (clear - BR0; rewrite N2Z.inj_mod, Z2N.id by lia; cbn; lia).
      assert (STR : Z.of_N (Z.to_N b1 mod 5) = b1 mod 5) by (clear - BR1; rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
      assert (OCV : Z.of_N (Z.to_N (lo + 256 * hi) mod ((if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) + 1))%N
                    = (lo + 256 * hi) mod 16385).
      { clear - BRL BRH. replace (if (DSL_BUF_MAX Lz <? SC_OUT)%N then DSL_BUF_MAX Lz else SC_OUT) with 16384%N by (vm_compute; reflexivity).
        rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
      set (oc := (lo + 256 * hi) mod 16385) in *.
      assert (OCR : 0 <= oc <= 16384) by (subst oc; pose proof (Z.mod_pos_bound (lo + 256 * hi) 16385 ltac:(lia)); lia).
      unfold BlkKeepC.WK in WK2. cbn [fst] in WK2. destruct WK2 as [LF2 SYMLO].
      pose proof (LibRepCur_def_rdi_r2 F d7 st2 m10 c7 slot z ds AOK MC10 SLT HPS7) as RDI.
      (* ==== the model: gzh <- hd_get ;; deflateParams_pm (no refusals in the r2 op) ==== *)
      apply evt_done. cbv beta zeta. rewrite ?LV, ?STR, ?OCV.
      apply implMD_hd_get11. cbv beta zeta.
      set (gzh := hd_lookup (zt_heads (d_t d7)) (ds_gzhead ds)) in *.
      destruct (deflateParams_pm gzh ds (mkZCall [] oc z) (b0 mod 11 - 1) (b1 mod 5)) as [ds' zr] eqn:ESP.
      (* ==== deflateParams(s, level, strategy) (the DU site, sp = SPF) ==== *)
      assert (SO_10 : rw_cells psegs m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { assert (SA : AddrU.img_lo <= PDSL_STATICS /\ PDSL_STATICS + 24 <= AddrU.img_hi) by (unfold PDSL_STATICS; lia).
        eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; clear - SA Z1 Z2 R5z; lia].
        eapply rw_cells_transport; [| exact MU79| exact WM79| cbn; clear - SA AL ALO CE; lia].
        eapply rw_cells_transport; [exact SO_6| exact MU7| exact WM7| cbn; clear - SA Z1 Z2 R5z; lia]. }
      assert (NTH7 : nthN slot (d_h d7) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := Z.lor hnv DEF_USED |}).
      { rewrite EH7, EH6, EDH5, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL4; lia). reflexivity. }
      subst w20.
      (* a0 in the site's form: the slot's address word *)
      replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c7) 0)) by (rewrite PWS7; reflexivity).
      apply implM_prefix'.
      eapply evt_cut.
      { eapply (deflateParams_siteO_r2 F d7 st2 m10 c7 slot z ds (Z.lor hnv DEF_USED) (b0 mod 11 - 1) (b1 mod 5) oc (A2 + 16));
          [ exact AOK | exact MC10 | exact DI7 | exact SLT | exact NTH7
          | exact (ZdHdrpApiU.used_set hnv)   (* revision 3: USED set in the slot's n (the model's first hstore) *)
          | exact SO_10
          | rewrite PWS7; unfold zs_curwR; rewrite Z.add_0_r; split; [exact CNI10| split; [exact CAI10| split; [exact CNO10| exact CAO10]]]
          | clear - Y1 Y4 AH; lia   (* revision 2: 0 <= sout < 2^64 (sc_out = A2 + 16, an arena payload) *)
          | exact OCR | pose proof (Z.mod_pos_bound b0 11 ltac:(lia)); lia | pose proof (Z.mod_pos_bound b1 5 ltac:(lia)); lia
          | exact (ZdRdiBlkDefU.lf2_d2_false ds _ _ LF2)
          | right; exact (ZdNoGuardU.rdi_deflate_bad_false gzh ds z 0 oc Z_BLOCK RDI)
          | exact (ZdRdiBlkDefU.symlo_c1_false ds _ _ SYMLO)
          | unfold P_U4_RET_PARAMS; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FRM2 ]. }
      cbv beta. intros ms11 PO11. unfold dpar_postO in PO11. rewrite ESP in PO11.
      destruct PO11 as (u0 & u1 & u2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & u3 & u4 & u5 & u6 & fc11 & m11 & -> & FRM11 & RCR & MC11 & DI11
                        & CUR11 & OLEN & OBY & OUT11 & SO_11 & PR1011).
      (* the two locals (pend / bits, zeroed at +0x7a8) carried from m5 to m11 *)
      assert (LOC11 : forall A, (A = ac_sp F + 1152 \/ A = ac_sp F + 1204) -> rw_cells psegs m5 A [C4 (Z_to_bv 64 0)] ->
                      rw_cells psegs m11 A [C4 (Z_to_bv 64 0)]).
      { intros A HA R5.
        assert (R10 : rw_cells psegs m10 A [C4 (Z_to_bv 64 0)]).
        { eapply rw_cells_transport; [| exact MU10| exact WM10| cbn; clear - HA PVT ALO CE; lia].
          eapply rw_cells_transport; [| exact MU79| exact WM79| cbn; clear - HA; lia].
          eapply rw_cells_transport; [| exact MU7| exact WM7| cbn; clear - HA PVT ALO CE; lia].
          eapply rw_cells_transport; [exact R5| exact MU6| exact WM6| cbn; clear - HA; lia]. }
        eapply (rw_cells_presP_keepO F (winVP F) m10 m11); [exact R10| exact PR1011| clear - HA; lia| cbn; clear - HA AAB AB47; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. clear - HA Ha X. lia. }
      pose proof (LOC11 _ (or_introl eq_refl) L0') as LP11. pose proof (LOC11 _ (or_intror eq_refl) L3') as LB11.
      (* ==== the model: rc ; deflatePending14_m ds' ; the second hstore ==== *)
      rewrite (ret_pc_even P_U4_RET_PARAMS) by (unfold P_U4_RET_PARAMS; cbn; lia).
      apply evt_done. cbv beta zeta.
      destruct (deflatePending14_m ds') as [[prc pend] pbits] eqn:EPD.
      unfold ZArmsGen.hstore. apply implMD_modify_bind. cbv beta.
      set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in *.
      set (d8 := sd_h d7 (set_nthN slot (d_h d7) e2)) in *.
      assert (HL7 : length (d_h d7) = 16%nat) by exact (vw_h_len _ (di_wf _ DI7)).
      assert (EDH8 : d_h d8 = set_nthN slot (d_h d7) e2) by (unfold d8; destruct d7; reflexivity).
      assert (NTH8 : nthN slot (d_h d8) h_empty = e2).
      { rewrite EDH8, nthN_nth, set_nthN_set_nth, nth_set_nth_same by (clear - SLT HL7; lia). reflexivity. }
      (* ==== +0x8b8: s1 := rc ; deflatePending(s, &pend, &bits) (the DU site) ==== *)
      apply implM_prefix'.
      rewrite PWS7.
      eapply (u4_s7 _ (ac_sp F) pv (Z_to_bv 64 (zr_rc zr)) m11 FR2 fc11); [clear - CE AL ALO; lia| clear - AAB AB47; lia|].
      replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws c7) 0)) by (rewrite PWS7; reflexivity).
      eapply evt_cut.
      { eapply (deflatePending_siteO_r2 F d8 st2 m11 c7 slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) (Z_to_bv 64 0) (Z_to_bv 64 0));
          [ exact AOK | exact MC11 | exact SLT | exact NTH8 | exact LP11 | exact LB11
          | unfold P_U4_RET_PEND; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity | exact FRM11 ]. }
      cbv beta. intros ms12 PO12. unfold dpd_postO in PO12. rewrite EPD in PO12.
      destruct PO12 as (w0 & w1 & w2 & g1 & g2 & g3 & g4 & g5 & g6 & g7 & w3 & w4 & w5 & w6 & fc12 & m12 & -> & FRM12
                        & PRC & PENDR & BITSR & MC12 & LP12 & LB12 & PR1112).
      exact (u4_tail_pend F d st m AOK c scr SB0 sc2 SB0b sc3 SB0c hl loc NOK NLE NSK V A16 CE ALO AAB AB47 AL AH RM1 RM3 slot hnv z ds st2 FR2 c2 pv SLT A2 Y1 Y4 Y5 b0 b1 d4 m4 LM_4 HN_4 SH2_4 MF04 m5 MU5 WM5 PR05 LA5 LBL5 HP5 m6 MU6 WM6 LA6 LBL6 HP6 pz Az tz INz Z1 Z2 R4z R5z PVP' PVT no m7 MU7 WM7 lo d6 MF56 hi d7 MF67 LA7 LBL7 HP7 m9 m10 MU10 WM10 MU79 WM79 PWS7 OCR ds' zr m11 RCR DI11 CUR11 OLEN OBY OUT11 SO_11 PR1011 prc pend pbits EPD NTH8 w0 w1 w2 g1 g2 g3 g4 g5 g6 g7 w3 w4 w5 w6 fc12 m12 FRM12 PENDR BITSR MC12 LP12 LB12 PR1112).
  Qed.

  (**     /       the budget lift. Op 4 keeps its budget under the stream facts BudKeepC.PSd (11-15 BudConc.v l.118-119
      bud_keep_params, BlkConc.v l.112-113 blk_keep_params; the r2 op 4 is the 11-15 op, so the PSd rows stay), so the lift is
      ArmBud_r2.arm_stmtPxB_of PSd 4 LR_PSD with the     field LR_PSD of sites/du/LibRepBud_r2.v (         ) *)
  Hypothesis LR_PSD : LR_PSD_stmt librep hp.
  Hypothesis BK4 : bud_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.
  Hypothesis BKK4 : blk_keep zstepD zkill_def zkill_inf zser_def zser_inf BudKeepC.PSd 4%N.

  Theorem U_A04_proof : U_A04_stmt zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Proof.
    unfold U_A04_stmt.
    exact (arm_stmtPxB_ofP zstepD zkill_def zkill_inf zser_def zser_inf librep hp BudKeepC.PSd 4%N LR_PSD U_A04_core BK4 BKK4).
  Qed.
End ArmU4.
