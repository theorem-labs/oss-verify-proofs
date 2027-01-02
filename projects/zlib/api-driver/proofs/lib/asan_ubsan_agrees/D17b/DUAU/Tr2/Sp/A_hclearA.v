(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Sp/A_hclearA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Sp/A_hclearA.v (            unreplayed edition, md5
   1849af7ca58cd8a62a26c28e050267a4) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r2 (           ,       ;            's finding): the rt_cellsA window is now [AddrAU.seg2_lo,
   AddrAU.d__ZN6__asan11kHighMemEndE + 24), the span of the cells D6A/RtCellsA.rt_cellsA reads (r2 AU addresses: the .got
   slots .got+0x50 .. +0x80, A_SHGOT .got+0x60, A_UARGOT .got+0xb8, a___asan_memcpy_1, REAL(memcpy) / REAL(memset), the shadow
   variable, the UAR flag, replace_intrin_cached, and kHighMemEnd / kMidMemBeg / kMidMemEnd = the last 24 bytes); r1's
   [seg2_lo, seg3_hi) also held dsl.c's statics (fa_ready .. sc_win), which a caller's write set may hold. The premise is
   only WEAKER than r1's; the 11-15 window [       ,        ) was likewise the runtime cells' span. *)
(* RETARGET r1 (           ,                    +              ): the 11-15 runtime-cell window [       ,        ) of rt_cellsA_munch -> [AddrAU.seg2_lo, (AddrAU.d__ZN6__asan11kHighMemEndE + 24)), the AU image's RW segments, which hold every AU rt_cellsA cell (     segment terms). *)
(* b6 DRAFT, UNBUILT: the NON-WALK part of the both twin of                    under the split by name (cut:                    ); the walk is in A_hclearAW.v *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(* reloc14 17d572fee9f3179fa264110545128561 *)
(*           (ASan family (c), r1           , proved): dsl_hclear on the set-16 dsl ASan image in the footprint form, the
   twin of               's dsl_hclear_seg (a segment lemma: one continuation per exit). The ASan body
   (asan/arm/dsl_hclear-asan.dis,        , 62 insns) has a 32-byte frame, checks the slot's kind and pointer words
   through V's shadow, clears the kind with a store and the pointer / size words with __asan_memset(&h->p, 0, 16)
   (mmap-port's CalleeF6a.asan_memset_run6aF, a Section hypothesis), then returns or tail-jumps to deflateEnd (kind 3)
   or inflateEnd (kind 4) with a0 = p. U's bounds traps are not in the ASan build.
   [vhull_ok]: V's 64-byte-aligned hull has writable shadow, and that shadow is in the footprint: __asan_memset's
   region check loads aligned shadow words around its range (CalleeF6a.win_shad_rng, Callee6a.asan_win). V lies in
   target_run's fake frame (64-aligned, a multiple of 64 long), whose shadow FrameOccA's post makes writable and
   whose footprint afake_rng holds. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* shr3_lit, fix0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16.                    (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.                    (* filled_cells, stk_mapped, zero_window_eq *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_DSL_HCLEAR : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_hclear.
Definition A_DEFLATE_END : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd.
Definition A_INFLATE_END : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateEnd.

#[local] Abbreviation mem := (word -> option byte).

(** the handle list with slot [i] zeroed (U_hclear's, restated so that no U-image file enters the ASan cone) *)
Definition hclear_list (hs : list (Z * Z * Z)) (i : nat) : list (Z * Z * Z) := firstn i hs ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.hzero :: skipn (S i) hs.
Lemma hclear_list_length : forall hs i, (i < length hs)%nat -> length (hclear_list hs i) = length hs.
Proof.
  intros hs i H. unfold hclear_list. rewrite length_app, firstn_length_le by lia. cbn [length].
  rewrite length_skipn. lia.
Qed.

(** V's 64-byte-aligned hull *)
Definition vhull_lo (vA : Z) : Z := 64 * (vA / 64).
Definition vhull_hi (vA : Z) : Z := 64 * ((vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE + 63) / 64).
Definition vhull_ok (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (vA : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (vhull_lo vA) (vhull_hi vA - vhull_lo vA)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhull_lo vA))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhull_hi vA)
          - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhull_lo vA)).

(** what the clearing path writes: the slot, the frame and __asan_memset's stack window, and that window's shadow *)
Definition hclear_ws (hA sp : Z) : list (Z * Z) :=
  [(hA, hA + 24); (sp - 4128, sp);
   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4128), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 4128) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (sp - 4128) 4096))].

(** the runtime cells survive writes that miss the image's runtime-data pages [       ,        ) *)
Lemma rt_cellsA_munch : forall W m m',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch W m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
  (forall x, AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside W x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros W m m' RT MU WM OUT.
  assert (K : forall x, AddrAU.seg2_lo <= x < (AddrAU.d__ZN6__asan11kHighMemEndE + 24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rd_keep psegs m m' x).
  { intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.rd_keep_eq.
    - apply MU. rewrite wa_unsigned by lia. apply OUT. exact Hx.
    - apply WM. }
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in RT |- *.
  destruct RT as ((SG & SV) & UO & UG & (C1 & C2 & C3 & C4) & (L1 & L2)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in SG, SV.
  unfold uar_on, A_UAR in UO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR in UG.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
  split; [split|]; [| | split; [| split; [| split]]].
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact SG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact SV|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold uar_on, A_UAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact UO|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT, A_UAR.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact UG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem in *. split; [| split; [| split]].
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C1| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C2| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C3| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.cell_keep; [exact C4| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_layoutA in *. split.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact L1|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact L2|]. intros x Hx. cbn in Hx. apply K. lia.
Qed.

(* a byte outside what __asan_memset changed (its range, its stack window, that window's shadow; StackA.stk_out) *)
Local Ltac notin_fr :=
  let HH := fresh "HH" in
  intros HH;
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges] in HH;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in HH;
  rewrite ?Z2Nat.id in HH by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 in HH by lia;
  Z.div_mod_to_equations; lia.

(* a byte outside the clearing path's write set [hclear_ws] *)
Local Ltac out_ws :=
  unfold hclear_ws; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz;
  rewrite ?Z2Nat.id by (rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
  rewrite ?Z.shiftr_div_pow2 by lia; repeat split; try exact I; Z.div_mod_to_equations; lia.

Section HclearA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memset_run6aF.

  (** the memory after the clearing path, as every exit with a nonzero kind sees it *)
  Definition hclr_mem (vA slot sp lo : Z) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m m' : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h v (hclear_list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h v) (Z.to_nat slot)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (hclear_ws (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VH_OFF + 24 * slot) sp) m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' sp 4128.
End HclearA.
