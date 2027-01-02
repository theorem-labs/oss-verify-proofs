(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_u32.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_u32.v (            unreplayed edition, md5
   02cb51aec4e811500154d674c8b118dc) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* DU NAMES (                   /       ): the       DU texts this file uses, image-free names only (value functions,
   Props over values, pure list lemmas; none carries a DU address or a DU walk): H_u16 {u16_bounds, u16_fun, u16_pc, u16_val}; U_u32 {obyte, u32_fun, u32_pc, u32_val}. *)
(*                             (      ): over                                                            3 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* b6 DRAFT, UNBUILT: the NON-WALK part of the both twin of                under the split by name (cut:                    ); the walk is in A_u32W.v *)
(* b6 DRAFT, UNBUILT: both twin of                (template md5         ); made by                         *)
(*           (ASan VM reads, family (a), r2             the footprint form,                      , A_u16f r2's premises;
   StepF's call closes the callee's rng premises from the caller's): dsl_u32 on the set-16 dsl ASan image, the twin of            's
   dsl_u32_spec (its model u32_val / u32_pc, imported). On ASan dsl_u32 is two calls of dsl_u16 (A_u16f.dsl_u16_specA)
   and a zero-extending combine; the frame saves ra, s0, s1. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_u16f.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_U32 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_u32.

(* four operand bytes are two pairs *)
Lemma u32_u16 : forall fe payload pc0,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_fun fe payload pc0
  = (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe payload pc0) + 65536 * fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe payload (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe payload pc0))),
     snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe payload (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_fun fe payload pc0)))).
Proof.
  intros fe payload pc0. unfold u32_fun, u16_fun.
  destruct (obyte fe payload pc0) as [a pc1]. destruct (obyte fe payload pc1) as [b pc2].
  simpl. destruct (obyte fe payload pc2) as [c pc3]. destruct (obyte fe payload pc3) as [d pc4].
  simpl. f_equal. lia.
Qed.

(* the combine after the two dsl_u16 calls: (b << 16 | a) zero-extended to 32 bits *)
Lemma u32_combine : forall v payload, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_pc v <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_frame_end v ->
  Z.lor (Z.shiftl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_val (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_pc v payload)) payload mod 18446744073709551616) 16 mod 18446744073709551616)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_u16.u16_val v payload mod 18446744073709551616) mod 4294967296 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_val v payload.
Proof.
  intros v payload LE.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [RA PA].
  set (pc1 := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  pose proof (u16_bounds (mv_frame_end v) payload pc1 ltac:(lia)) as [RB _].
  unfold u32_val. rewrite u32_u16. cbn [fst]. fold pc1.
  unfold u16_val, u16_pc in *. cbn [mv_frame_end mv_pc set_pc]. fold pc1.
  set (a := fst (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  set (b := fst (u16_fun (mv_frame_end v) payload pc1)) in *.
  rewrite (Z.mod_small a) by lia. rewrite (Z.mod_small b) by lia.
  rewrite shl_mod64_small by lia. rewrite lor_pow2 by lia. rewrite Z.mod_small by lia. lia.
Qed.

(* shadow facts survive writes that miss the shadow band [SHB, HIGHMEM_LO) (every client write does) *)
Lemma shz0_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW H MU. unfold shz0, u8ro in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma shz_munch : forall segs W m m' P len, 0 <= P -> P + len <= 2 ^ 47 -> 0 < len ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz segs m' P len.
Proof.
  intros segs W m m' P len HP HE HL HW (r & LAST & H) MU. exists r. split; [exact LAST|]. unfold u8ro in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact H| exact MU|].
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply HW. unfold nshz, shadow_of, SHB, HIGHMEM_LO in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. Z.div_mod_to_equations. lia.
Qed.

(* the ASan body clobbers a1 .. a7 (dsl_u16's) and keeps s0 / s1 *)
Definition dsl_u32_postA (x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 x16 x17 : word) (m' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 16, vA + 24); (sp - 48, sp)] m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u32.u32_pc v payload)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).