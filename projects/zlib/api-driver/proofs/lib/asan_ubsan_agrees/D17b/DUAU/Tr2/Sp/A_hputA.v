(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_hputA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_hputA.v (            unreplayed edition, md5
   006a2ddf2b2be2964bddf07dcfc6746d) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r2 (           ,       ;            's finding): the rt_cellsA window is now [AddrAU.seg2_lo,
   AddrAU.d__ZN6__asan11kHighMemEndE + 24), the span of the cells D6A/RtCellsA.rt_cellsA reads (r2 AU addresses: the .got
   slots .got+0x50 .. +0x80, A_SHGOT .got+0x60, A_UARGOT .got+0xb8, a___asan_memcpy_1, REAL(memcpy) / REAL(memset), the shadow
   variable, the UAR flag, replace_intrin_cached, and kHighMemEnd / kMidMemBeg / kMidMemEnd = the last 24 bytes); r1's
   [seg2_lo, seg3_hi) also held dsl.c's statics (fa_ready .. sc_win), which a caller's write set may hold. The premise is
   only WEAKER than r1's; the 11-15 window [       ,        ) was likewise the runtime cells' span. *)
(* DU NAMES (                   /       ): the       DU texts this file uses, image-free names only (value functions,
   Props over values, pure list lemmas; none carries a DU address or a DU walk): H_hput {hput_list, hput_after_hclear}; U_u8 {u8_pc, u8_pre, u8_val}. *)
(* RETARGET r1 (           ,                    +              ): the 11-15 runtime-cell window [       ,        ) -> [AddrAU.seg2_lo, (AddrAU.d__ZN6__asan11kHighMemEndE + 24)) (as A_hclearA). *)
(* RETARGET r1 DU (                  ): 11-15 DU/Sp/H_flag ->       D17b/DUA/Tr2/Sp/H_flagP (flag_val / flag_vmc are
   D17b/DU/Tr2/Sites/dsl_flag_spec_r2's); DU/Sp/H_hput ->       D17b/DU/Tr2/Sp/H_hput (image-free names only). *)
(*                             (      ): over                                                              2 border Require(s) re-pointed at the twin's D17b/ texts, 7 line(s) changed; nothing else differs *)
(* b6 (                ), seat of               the NON-WALK part of the both twin of                  under the split by name (cut:                    ); the walk is in A_hputAW.v *)
(* b6 (                ), seat of               both twin of                  (template md5         ); made by                         *)
(* reloc14 4d07febea097b7cef02cd0eb8a19c98a *)
(*           (ASan family (c),           ): dsl_hput on the set-16 dsl ASan image in the footprint form, the twin of
   DU/Sp/H_hput's dsl_hput_seg / dsl_hput_tail. The ASan body (asan/arm/dsl_hput-asan.dis,        ) has a 64-byte
   frame (ra, s0 - s5), inlines dsl_u8 (the operand byte, with the payload's partial-granule shadow check; THE BOTH
   IMAGE,        , has the same frame, the same slots and the same saved registers, but CALLS dsl_u8, frame 16,
   below its frame, and has two UBSan checks in the tail: V 8-aligned, the slot's address does not wrap), calls
   dsl_hclear(V, u8 mod 16) (A_hclearA.dsl_hclear_segA), then stores the new handle's kind, pointer and size into the
   slot, each behind a check of V's shadow. As on U, the head (dsl_hput_segA) is a segment lemma whose destructor exits
   (deflateEnd for kind 3, inflateEnd for kind 4: hput_kdtor) stay open to the caller, and the tail from dsl_hclear's
   return address (dsl_hput_tailA) runs over any record. On ASan V lies below the stack (target_run's fake frame), and
   dsl_hclear's __asan_memset needs its 4 KiB window below dsl_hput's frame, its zero shadow and V's hull (vhull_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition A_DSL_HPUT : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput.
Definition A_HPUT_RET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hput + 0x50)).   (** dsl_hclear's return address inside dsl_hput,         *)

(** clearing then storing = storing (H_hput.hput_after_hclear, over A_hclearA's hclear_list) *)
Lemma hput_after_hclearA : forall hs i e, (i < length hs)%nat -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.H_hput.hput_list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list hs i) i e = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.H_hput.hput_list hs i e.
Proof.
  intros hs i e Hi. unfold hput_list, hclear_list.
  rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag, firstn_firstn, Nat.min_id by lia. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app, length_firstn, Nat.min_l by lia. replace (S i - i)%nat with 1%nat by lia.
  rewrite skipn_firstn_comm. replace (i - S i)%nat with 0%nat by lia. cbn. reflexivity.
Qed.

(* ================================================================= *)
(** ** the tail:         .. ret, over ANY record (the destructor may have run before it) *)
(* ================================================================= *)
Definition hput_tail_postA (ra : word) (x3 x4 : word) (s0 s1 : word) (x16 x17 : word) (s2 s3 s4 s5 : word)
    (x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (vv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (slot kind p n : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 : word) (m' : mem),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5
                 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 64, sp)] m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h vv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.H_hput.hput_list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h vv) (Z.to_nat slot) (kind, p, n))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp.

(* ================================================================= *)
(** ** the head: entry .. dsl_hclear, as a CPS segment with the destructor exits open *)
(* ================================================================= *)
(** what dsl_hput can write: the pc word, the slot, the stack from its frame down through __asan_memset's window, and
    that window's shadow *)
Definition hput_ws (vA slot sp : Z) : list (Z * Z) :=
  [(vA + 16, vA + 24); (vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 4192, sp);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4192), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4192) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (sp - 4192) 4096))].

(* shadow facts survive a write set that misses their own shadow bytes *)
Lemma shz0_munch_out : forall W m m' P len, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros W m m' P len S M O. unfold shz0, u8ro in *. eapply bytes_at_munch; [exact S| exact M|].
  intros i Hi. rewrite repeat_length in Hi. apply O. lia.
Qed.

Lemma shz_munch_out : forall W m m' P len, 0 <= P -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' ->
  (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P len) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros W m m' P len HP HL (r & L & S) M O. exists r. split; [exact L|]. unfold u8ro in *.
  eapply bytes_at_munch; [exact S| exact M|]. intros i Hi. apply O. rewrite (nshz_lenA P len r HP HL). lia.
Qed.

(* an object's shadow ends at or below the shadow of any 8-aligned address past it *)
Lemma shadow_end_le : forall a n b, 0 <= a -> 0 < n -> a + n <= b -> b mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz a n) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of b.
Proof.
  intros a n b A N B M. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma hclear_list_wfA : forall hs i, Forall OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.h_wf hs -> Forall OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.h_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list hs i).
Proof.
  intros hs i WF. unfold hclear_list. apply Forall_app. split; [apply Forall_firstn'; exact WF|].
  constructor; [cbn; unfold zi31, zu64; lia|]. apply Forall_skipn'. exact WF.
Qed.

Lemma set_h_wfA : forall v hs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v -> length hs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.NHANDLES -> Forall OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.h_wf hs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h v hs).
Proof. intros v hs WF L Fa. destruct WF; split; cbn; assumption. Qed.

Section Head.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
            (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (payload : list byte) (kind p n lo : Z) (m : mem).
  Hypothesis PRE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 p.
  Hypothesis Hn : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.zu64 n.
  Hypothesis LOA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo.
  Hypothesis LO : lo + 4192 <= sp.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis VLOW : vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= lo.
  Hypothesis SEPP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v <= lo.
  Hypothesis PLP : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v.
  Hypothesis RT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m.
  Hypothesis SZV0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis SZP0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis VHU : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.vhull_ok RNG m vA.
  Hypothesis SZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 64) 4128.
  Hypothesis RV : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE.
  Hypothesis RP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v).
  Hypothesis VIM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA.

  Definition hslot : Z := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val v payload) mod 16.
  Definition hv1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc v).
  (** the record dsl_hput leaves (whatever the victim was) *)
  Definition hvmc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h hv1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp.H_hput.hput_list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) (Z.to_nat hslot) (kind, p, n)).

  Lemma hslot_range : 0 <= hslot < 16.
  Proof. unfold hslot. apply Z.mod_pos_bound. lia. Qed.

  (** the facts every exit carries: the payload, the runtime cells, the shadows, the write set so far *)
  Definition hput_inv (m' : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 64) 4128
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (hput_ws vA hslot sp) m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m'.
  (** the memory dsl_hput returns with *)
  Definition hput_memA (m' : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA hvmc /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp /\ hput_inv m'.
  (** the memory at a destructor's entry: the slot cleared, dsl_hput's frame live *)
  Definition hput_dmemA (m' : mem) (j8 : list byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h hv1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) (Z.to_nat hslot))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp + -64)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp + -64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1]
    /\ hput_inv m'.

  (* a byte of the shadow band, of the runtime pages or of the payload, against a write set inside V and the stack *)
  Local Ltac out3 :=
    intros x Hx; pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & SEP'); pose proof hslot_range;
    pose proof RV as RV'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng in RV'; pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc);
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside]; repeat split; try exact I; lia.
  Local Ltac sub3 := intros x Hx; unfold hput_ws, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF in *; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hx |- *; repeat split; try exact I; lia.

  Lemma out_W0 : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO \/ AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(vA + 16, vA + 24); (sp + -80, sp)] x.
  Proof. out3. Qed.
  Lemma out_K0 : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO \/ AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot, vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)] x.
  Proof. out3. Qed.
  Lemma out_T : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO \/ AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside [(vA + 192 + 24 * hslot, vA + 192 + 24 * hslot + 24); (sp - 64, sp)] x.
  Proof. out3. Qed.
  Lemma sub_W0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp [(vA + 16, vA + 24); (sp + -80, sp)] (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_K0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp [(vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot, vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)]
                        (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_T : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp [(vA + 192 + 24 * hslot, vA + 192 + 24 * hslot + 24); (sp - 64, sp)] (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_clr : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot) (sp + -64)) (hput_ws vA hslot sp).
  Proof.
    unfold hclear_ws. replace (sp + -64 - 4128) with (sp - 4192) by lia. sub3.
  Qed.

  Lemma hput_inv_m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v) payload -> hput_inv m.
  Proof.
    intros PB. split; [exact PB|]. split; [exact RT|]. split; [exact SZV0|]. split; [exact SZP0|]. split; [exact SZS|].
    split; [apply munch_refl | apply wmono_refl].
  Qed.

  (** across a write set that misses the shadow band, the runtime pages and the payload *)
  Lemma hput_inv_band : forall W m1 m2, hput_inv m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 m2 ->
    (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO \/ AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.sub_fp W (hput_ws vA hslot sp) -> hput_inv m2.
  Proof.
    intros W m1 m2 (PB & RT1 & SV1 & SP1 & SS1 & MU1 & WM1) MU WM OUT SUB.
    pose proof PRE as (_ & _ & VP & _ & PL & _ & _ & PP & _).
    pose proof (amem_rng_bnd _ _ RV) as [? ?]. pose proof (amem_rng_bnd _ _ RP) as [? ?].
    pose proof (@ATOP_lo rc). unfold hput_inv. unfold VSIZE in *.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - unfold u8ro in *. eapply bytes_at_munch; [exact PB| exact MU|]. intros i Hi. apply OUT. right; right. lia.
    - eapply rt_cellsA_munch; [exact RT1| exact MU| exact WM|]. intros x Hx. apply OUT. right; left. exact Hx.
    - eapply shz0_munch; [lia| lia| lia| | exact SV1| exact MU]. intros x Hx. apply OUT. left. exact Hx.
    - eapply shz_munch; [lia| lia| lia| | exact SP1| exact MU]. intros x Hx. apply OUT. left. exact Hx.
    - unfold stk_shz0 in *. eapply shz0_munch; [lia| lia| lia| | exact SS1| exact MU]. intros x Hx. apply OUT. left. exact Hx.
    - eapply munch_trans; [exact MU1|]. eapply munch_weaken; [exact SUB| exact MU].
    - eapply wmono_trans; [exact WM1| exact WM].
  Qed.

  (** across dsl_hclear's clearing path, whose write set holds __asan_memset's window shadow (in the band) *)
  Lemma hput_inv_clr : forall m1 m2, hput_inv m1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot) (sp + -64)) m1 m2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (sp + -64) 4128 -> hput_inv m2.
  Proof.
    intros m1 m2 (PB & RT1 & SV1 & SP1 & SS1 & MU1 & WM1) MU WM SS2.
    pose proof PRE as (_ & AL & VP & _ & PL & _ & _ & PP & SEP).
    pose proof (amem_rng_bnd _ _ RV) as [? ?]. pose proof (amem_rng_bnd _ _ RP) as [? ?].
    pose proof (@ATOP_lo rc). unfold hput_inv. unfold VSIZE in *.
    pose proof (shadow_topA vA 648 RV ltac:(lia)) as [SVa SVb].
    pose proof (shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SPa SPb].
    pose proof (shadow_end_le vA 648 (sp - 4192) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as SVc.
    pose proof (shadow_end_le (mv_prog v) (mv_prog_len v) (sp - 4192) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as SPc.
    pose proof (shadow_topA (sp - 4192) 4096 ltac:(right; unfold HIGHMEM_LO; lia) ltac:(lia)) as [WS0 WST].
    pose proof RV as RV'. pose proof RP as RP'. unfold amem_rng in RV', RP'.
    assert (WIN : forall x, outside (hclear_ws (vA + VH_OFF + 24 * hslot) (sp + -64)) x <->
                            outside [(vA + 192 + 24 * hslot, vA + 192 + 24 * hslot + 24); (sp - 4192, sp + -64);
                                     (shadow_of (sp - 4192), shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096))] x).
    { intros x. unfold hclear_ws, VH_OFF. replace (sp + -64 - 4128) with (sp - 4192) by lia. reflexivity. }
    pose proof hslot_range as SR.
    split; [| split; [| split; [| split; [| split; [| split]]]]].
    - unfold u8ro in *. eapply bytes_at_munch; [exact PB| exact MU|]. intros i Hi. apply WIN. cbn [outside].
      unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
    - eapply rt_cellsA_munch; [exact RT1| exact MU| exact WM|]. intros x Hx. apply WIN. cbn [outside].
      unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
    - eapply shz0_munch_out; [exact SV1| exact MU|]. intros x Hx. apply WIN. cbn [outside].
      unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
    - eapply shz_munch_out; [lia| lia| exact SP1| exact MU|]. intros x Hx. apply WIN. cbn [outside].
      unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
    - exact SS2.
    - eapply munch_trans; [exact MU1|]. eapply munch_weaken; [exact sub_clr| exact MU].
    - eapply wmono_trans; [exact WM1| exact WM].
  Qed.

  (* dsl_hput's frame survives dsl_hclear's two write sets *)
  Lemma frame_k0 : forall m1 m2 cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (sp + -64) cs -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot, vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)] m1 m2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (sp + -64) cs.
  Proof.
    intros m1 m2 cs FR CS MU WM. pose proof hslot_range. unfold VH_OFF, VSIZE in *.
    eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. rewrite CS. cbn. lia.
  Qed.
  Lemma frame_clr : forall m1 m2 cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (sp + -64) cs -> Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) = 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.hclear_ws (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * hslot) (sp + -64)) m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 m2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m2 (sp + -64) cs.
  Proof.
    intros m1 m2 cs FR CS MU WM. pose proof hslot_range. pose proof (@ATOP_lo rc). unfold VH_OFF, VSIZE in *.
    pose proof (shadow_topA (sp - 4192) 4096 ltac:(right; unfold HIGHMEM_LO; lia) ltac:(lia)) as [WS0 WST].
    eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. rewrite CS. unfold hclear_ws.
    replace (sp + -64 - 4128) with (sp - 4192) by lia. cbn [disjoint_from]. unfold HIGHMEM_LO in *. lia.
  Qed.

  (** the exits dsl_hput leaves to its caller: the return (no destructor ran), and a destructor's entry [A] with
      a0 = the victim p0, ra = dsl_hclear's return address and dsl_hput's frame live *)
  Definition hput_kret (Q : machine_state -> Prop) : Prop :=
    forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      hput_memA m' ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Definition hput_kdtor (Q : machine_state -> Prop) (A p0 : Z) : Prop :=
    forall (m' : mem) (j8 : list byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      hput_dmemA m' j8 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (Z_to_bv 64 A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p)
                                (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 hslot) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                                x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (Z_to_bv 64 A) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End Head.
