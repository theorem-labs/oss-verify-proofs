(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(*                             (      ): over                                                             4 border Require(s) re-pointed at the twin's D17b/ texts, 7 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the both twin of                 (template md5         ): dsl_take's contract and its walk, RE-WALKED on the both listing (dsl_take,        , 81 instructions, B l.92062-     ). THE STATEMENT (dsl_take_postA, dsl_take_specA) IS THE TEMPLATE's WORD FOR WORD. THE BOTH CODE: six saves (s4 = the shadow base; ASan five, s3); the two operand bytes by TWO CALLS of dsl_u8 (ASan: one call of dsl_u16), put together as hi << 8 | lo; UBSan's tests: V 8-aligned, prog + pc does not wrap and is not null, the out slot 8-aligned (each from a premise the template already has); the stack need is 48 + 16 = 64 as on ASan *)
(*           (ASan VM reads, family (a), r2             the footprint form,                      , A_u16f r2's premises
   plus the out slot OA and its shadow byte): dsl_take, the twin of             's dsl_take_spec (its model take_w /
   take_vmc / take_rem, imported). dsl_take checks the shadow of V's pc / frame_end / prog and of the out slot OA, and
   returns "" (.str.28) past the frame: take_ptrA is take_ptr with that address. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_take.
(* RETARGET (                    ,                                ): the callee's statement 11-15 Sp/A_u8FW.dsl_u8_specA has no
   AU module; it is the AU site sites/au/dsl_u8_specA_r2 (the 11-15 statement carried,          ), PROVED by          
   (                              , placed in      ): the two calls below use that theorem. No other change. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_TAKE : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_take.
Definition A_EMPTY_STR : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___str__28.     (** the "" dsl_take returns past the frame (.rodata) *)

Definition take_ptrA (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) : Z :=
  let pc1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_pc v payload in
  if pc1 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_frame_end v then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + pc1 else A_EMPTY_STR.

(* the shadow address of V's field at literal offset c, in the form shz_rd's read facts name (base + k) *)
Ltac vsh2 x c :=
  let k := eval vm_compute in (c / 8) in
  shr3_lit x c;
  replace (Z.shiftr x 3 + k + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) with (Z.shiftr x 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + k) by lia.

(** the 16-bit operand as the both code reads it: two 8-bit reads (the model's u16 is two obyte steps) *)
Lemma u16_two_u8A : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (P : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_val w P = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val w P + 256 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc w)) P
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_pc w P) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc w))).
Proof.
  intros w P. rewrite !u8_val_obyte, !(u8_pc_obyte _ P). unfold u16_val, u16_pc, u16_fun. destruct w. vmcbn.
  repeat match goal with |- context [obyte ?fe ?pl ?pc] =>
    let a := fresh "a" in let q := fresh "q" in
    destruct (obyte fe pl pc) as [a q]; cbn [fst snd]; vmcbn end.
  split; [lia| reflexivity].
Qed.

(** hi << 8 | lo of two bytes is lo + 256 * hi, in the stepper's form (checked over all 256 x 256 values) *)
Fixpoint checkN2 (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkN2 k' f end.
Lemma checkN2_sound : forall k f, checkN2 k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkN2] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply IH; [exact H2| lia].
Qed.
Lemma lor_two_bytesA : forall b1 b2, 0 <= b1 < 256 -> 0 <= b2 < 256 ->
  Z.lor (Z.shiftl b2 8 mod 18446744073709551616) b1 = b1 + 256 * b2.
Proof.
  intros b1 b2 H1 H2. apply Z.eqb_eq.
  assert (A : checkN2 256 (fun x => checkN2 256 (fun y => Z.lor (Z.shiftl y 8 mod 18446744073709551616) x =? x + 256 * y)) = true)
    by (vm_compute; reflexivity).
  pose proof (checkN2_sound 256 _ A b1 H1) as B. cbv beta in B.
  exact (checkN2_sound 256 _ B b2 H2).
Qed.

(* the both dsl_take's own a0 .. a7 and dsl_u8's a1 .. a5 *)
Definition dsl_take_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (take_ptrA v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_take.take_vmc v payload cap) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OA [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_take.take_w v payload cap))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OA 8.

Section TakeA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  Lemma dsl_take_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA OA : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v payload ->
    0 <= cap <= 65535 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= OA) -> (OA + 8 <= sp - 64 \/ sp <= OA) ->
    (OA + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= OA) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> lo + 64 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 64) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OA 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng OA 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= OA ->
    (* r2: the footprint, as A_u16f r2's, plus the out slot and its shadow byte *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OA 8 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OA) 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG (dsl_take_postA x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_TAKE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO LOA SEPV SEPP PLP SHB0 SZV SZP SZO RV RP RO VIM OIM
      FSTK FIMG FV FVS FP FPS FO FOS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
    pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
    pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia).
    assert (OB47 : OA + 8 <= 2 ^ 47) by (unfold amem_rng, SHB in RO; lia).
    pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (OA, OA + 8); (sp - 64, sp)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    assert (N1 : nshz OA 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((OA + 8 - 1) / 8 - OA / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* r2: the shadow footprints in the walk's address form *)
    assert (FVS' : rng RNG (Z.shiftr vA 3 + SHB) 81) by (rewrite N81 in FVS; unfold shadow_of in FVS; exact FVS).
    assert (FOS' : rng RNG (Z.shiftr OA 3 + SHB) 1) by (unfold shadow_of in FOS; exact FOS).
    assert (FSTK' : rng RNG lo (sp + -48 - lo)) by (eapply rng_sub'; [exact FSTK| lia]).
    (* the both code's two reads as the model's 16-bit read; UBSan's two alignment tests *)
    pose proof (u8_pre_next vA v payload PRE) as PRE1.
    pose proof (u16_two_u8A v payload) as [EU16 EPC16].
    pose proof (u8_val_range v payload) as R1. pose proof (u8_val_range (set_pc v (u8_pc v)) payload) as R2.
    pose proof (land7_mod8 vA ltac:(lia) AL) as LV7. pose proof (land7_mod8 OA ltac:(lia) OAL) as LO7.
    vat_open V.
    unfold A_DSL_TAKE.
    (* add sp,-48 ; 6 saves ; mv s0,a2 ; mv s1,a1 ; auipc ; ld GOT ; ld s4 = shadow base ; mv s3,a0 ; jal dsl_u8 *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (SZV1 : shz0 psegs mx vA 648) by (eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]);
      assert (SZP1 : shz psegs mx (mv_prog v) (mv_prog_len v)) by (eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]) end.
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA v payload lo);
      [exact V1| exact PB| exact MI| exact PRE| exact ST| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| split; [exact GOT| exact SHV]
      | exact SZV1| exact SZP1| exact RV| exact RP| exact VIM|].
    rename PC into V2. rename PC0 into PB2. rename PC1 into ST2. rename PC2 into SHB2. rename PC3 into SZV2. rename POST into SZP2.
    rename MI0 into MI2.
    (* mv s2,a0 ; mv a0,s3 ; jal dsl_u8 *)
    zstep. zstep. zstep.
    call (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof RNG (sp + -48) vA (set_pc v (u8_pc v)) payload lo);
      [exact V2| exact PB2| exact MI2| exact PRE1| exact ST2| lia| exact LOA| unfold VSIZE; lia| exact SEPP| exact PLP| exact SHB2
      | exact SZV2| exact SZP2| exact RV| exact RP| exact VIM|].
    rename PC into V3. rename PC0 into PB3. rename PC1 into ST3. rename PC2 into SHB3. rename PC3 into SZV3. rename POST into SZP3.
    match goal with H : mem_inv psegs ?mm |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename H into MI3 end.
    rewrite <- EPC16 in V3.
    pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as [RU PU].
    change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload) in RU.
    change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in PU.
    unfold shz0, VSIZE in SZV3. rewrite N81 in SZV3. unfold shadow_of in SZV3.
    vat_open V3.
    (* and a1,s3,7 ; bnez a1 (not taken: V is 8-aligned) *)
    zstep. zstep. brF_f B0. clear B0.
    (* mv a2,a0 ; add a0,s3,16 ; srl ; add ; lbu shadow(V+16) ; bnez *)
    zstep. zstep. zstep. zstep. vsh2 vA 16. shz_rd SZV3 2. zstep. zstep. if_false.
    (* add a1,s3,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    zstep. zstep. zstep. vsh2 vA 32. shz_rd SZV3 4. zstep. zstep. if_false.
    (* ld fe ; ld pc2 ; bgeu pc2,fe *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (u16_pc v payload) (mv_frame_end v)) as [LT|GE].
    - (* bytes left: the slice *)
      brF_f K1. clear K1.
      (* srl a1,s3,3 ; add ; lbu shadow(V) ; bnez *)
      zstep. zstep. shz_rd SZV3 0. fix0. zstep. zstep. if_false.
      (* ld a6 = prog ; add a1 = pc2 + prog ; bltu a1,a6 (no wrap: not taken) *)
      zstep. zstep. zstep. brF_f B1. clear B1.
      (* snez a6 ; seqz a7 ; xor ; beqz a6 *)
      zstep. zstep. zstep. zstep.
      replace (0 <? mv_prog v) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (u16_pc v payload + mv_prog v <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      change (Z.lxor (Z.b2z true) (Z.b2z false)) with 1.
      first [brF_f B2; try clear B2 | if_false].
      (* sll a2,8 ; add s1,1 ; or a2,s2 ; lui ; add ; and a7 ; and a2 ; remuw *)
      do 8 zstep.
      rewrite (lor_two_bytesA (u8_val v payload) (u8_val (set_pc v (u8_pc v)) payload) R1 R2).
      rewrite <- EU16. rewrite take_rem by lia.
      pose proof (Z.mod_pos_bound (u16_val v payload) (cap + 1) ltac:(lia)) as WB.
      (* sub a2 = fe - pc2 ; bltu avail,want *)
      zstep. zstep.
      remember (Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - u16_pc v payload)) as w eqn:Ew.
      assert (Hw : 0 <= w /\ u16_pc v payload + w <= mv_frame_end v /\ w <= cap) by (subst w; lia).
      assert (TW : take_w v payload cap = w).
      { unfold take_w. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
        exact (eq_sym Ew). }
      assert (TP : take_ptrA v payload = u16_pc v payload + mv_prog v).   (* the both code adds pc + prog *)
      { unfold take_ptrA. replace (u16_pc v payload <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT). lia. }
      assert (TV : take_vmc v payload cap = set_pc v (u16_pc v payload + w)) by (unfold take_vmc; rewrite TW; reflexivity).
      destruct (Z.ltb_spec (mv_frame_end v - u16_pc v payload) ((u16_val v payload) mod (cap + 1))) as [AW|WA].
      all: [> brF_t K4; clear K4; replace (Z_to_bv 64 (mv_frame_end v - u16_pc v payload)) with (Z_to_bv 64 w) by (f_equal; lia)
           | brF_f K4; clear K4; zstep; replace (Z_to_bv 64 ((u16_val v payload) mod (cap + 1))) with (Z_to_bv 64 w) by (f_equal; lia) ].
      (* lbu a3,0(a3) = shadow(V+16) again ; bnez *)
      all: shz_rd SZV3 2; zstep; zstep; if_false.
      (* add a4 = w + pc2 ; and a3,s0,7 ; sd a4,0(a0) (V's pc) ; beqz a3 (taken: the out slot is 8-aligned) *)
      (* SPEED (         ,          ): the 11-15 sentence `all: zstep; zstep; zstep; zstep; brF_t B3; clear B3.` cost 6.2 s
         user on the AU build; split per step, the store per goal *)
      all: zstep. all: zstep.
      1: zstep. 2: zstep.
      all: zstep. all: brF_t B3; clear B3.
      (* srl a0,s0,3 ; add ; lbu shadow(OA) ; bnez ; sd a2,0(s0) *)
      all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
             assert (SZOc : u8ro psegs mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
               by (pose proof (shz0_munch psegs _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
                   unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      all: zstep; zstep; shz_rd SZOc 0; fix0; zstep; zstep; if_false.
      (* SPEED: the store (11-15 `all: zstep.`, 4.0 s user) per goal *)
      1: zstep. 2: zstep.
      (* mv a0,a1 ; ld ra ; ld s0 ; ld s1 ; ld s2 ; ld s3 ; ld s4 ; add sp ; ret
         SPEED: the 11-15 one-sentence chain (4.1 s user) split per step *)
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: release_frame FR ST3 sp; zstep.
      all: apply evtF_done; unfold dsl_take_postA; rewrite TP, TV, TW; unfold VSIZE.
      all: do 9 eexists; split; [reflexivity|].
      all: split; [exact MU|]; split; [exact WM|]; split; [exact MI3|].
      all: split; [vat_close; replace (u16_pc v payload + w) with (w + u16_pc v payload) by lia; exact V3|].
      all: split; [exact PB|]; split; [exact ST3|]; split; [exact OC|].
      all: split; [split; [exact GOT| exact SHV]|].
      all: split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      all: split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      all: eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
    - (* past the frame: w = 0, the "" *)
      brF_t K1. clear K1.
      (* and a0,s0,7 ; bnez a0 (not taken: the out slot is 8-aligned) ; li a2,0 ; auipc ; add a1 = "" *)
      zstep. zstep. brF_f B3. clear B3. zstep. zstep. zstep.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZOc : u8ro psegs mc (Z.shiftr OA 3 + SHB) (repeat (Z_to_bv 8 0) 1))
          by (pose proof (shz0_munch psegs _ m mc OA 8 ltac:(lia) ltac:(lia) ltac:(lia) BAND SZO MU) as H;
              unfold shz0 in H; rewrite N1 in H; unfold shadow_of in H; exact H) end.
      zstep. zstep. shz_rd SZOc 0. fix0. zstep. zstep. if_false.
      zstep.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST3 sp. zstep.
      assert (TW0 : take_w v payload cap = 0)
        by (unfold take_w; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      assert (TP0 : take_ptrA v payload = A_EMPTY_STR)
        by (unfold take_ptrA; replace (u16_pc v payload <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE); reflexivity).
      apply evtF_done. unfold dsl_take_postA. rewrite TP0. unfold take_vmc. rewrite TW0, Z.add_0_r. unfold VSIZE.
      do 9 eexists. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI3|].
      split; [vat_close; exact V3|].
      split; [exact PB|]. split; [exact ST3|]. split; [exact OC|].
      split; [split; [exact GOT| exact SHV]|].
      split; [eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZV| exact MU]|].
      split; [eapply shz_munch; [lia| lia| lia| exact BAND| exact SZP| exact MU]|].
      eapply shz0_munch; [lia| lia| lia| exact BAND| exact SZO| exact MU].
  Qed.
End TakeA.
