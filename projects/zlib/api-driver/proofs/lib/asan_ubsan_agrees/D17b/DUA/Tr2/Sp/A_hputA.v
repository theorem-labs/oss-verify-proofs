(*           (           )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         ,
   lps         ) of 11-15         D17b/DUA/Sp/A_hputA.v (md5                                 ); names kept (   (c)); module paths by                  
   dsl_hput is byte-equal 11-15 / r2 (           , api-driver.asan); entry and dsl_hclear's return through the r2 AddrA; the DU model text from the r2 DU twin                       
   Hand changes: the 11-15 image range literals `[a1115] [a1115]` -> AddrA.img_lo (AddrA.img_hi - AddrA.img_lo); the
   11-15 runtime-data pages literal `[a1115] <= x < [a1115]` -> A_hclearA.A_rt_pages x (         's r2 predicate, its
   msg 8d8d06bf: the r2 runtime cells are six AddrA-named intervals, not one range), also unfolded in out3; the 11-15 numerals of A_HPUT_RET / A_DSL_HCLEAR in three `change`s -> their symbol + offset
   (addr! (AddrA.f_dsl_hput + 0xc4)) / AddrA.f_dsl_hclear. *)
(* reloc14 4d07febea097b7cef02cd0eb8a19c98a *)
(*           (ASan family (c),           ): dsl_hput on the set-16 dsl ASan image in the footprint form, the twin of
   DU/Sp/H_hput's dsl_hput_seg / dsl_hput_tail. The ASan body (asan/arm/dsl_hput-asan.dis, [a1115]) has a 64-byte
   frame (ra, s0 - s5), inlines dsl_u8 (the operand byte, with the payload's partial-granule shadow check), calls
   dsl_hclear(V, u8 mod 16) (A_hclearA.dsl_hclear_segA), then stores the new handle's kind, pointer and size into the
   slot, each behind a check of V's shadow. As on U, the head (dsl_hput_segA) is a segment lemma whose destructor exits
   (deflateEnd for kind 3, inflateEnd for kind 4: hput_kdtor) stay open to the caller, and the tail from dsl_hclear's
   return address (dsl_hput_tailA) runs over any record. On ASan V lies below the stack (target_run's fake frame), and
   dsl_hclear's __asan_memset needs its 4 KiB window below dsl_hput's frame, its zero shadow and V's hull (vhull_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst AddrEval Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import A_u16 ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import H_hput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.Sp Require Import A_hclearA A_hgetA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition A_DSL_HPUT : Z := AddrA.f_dsl_hput.
Definition A_HPUT_RET : Z := (addr! (AddrA.f_dsl_hput + 0xc4)).   (** dsl_hclear's return address inside dsl_hput, [a1115] *)

(** clearing then storing = storing (H_hput.hput_after_hclear, over A_hclearA's hclear_list) *)
Lemma hput_after_hclearA : forall hs i e, (i < length hs)%nat -> hput_list (hclear_list hs i) i e = hput_list hs i e.
Proof.
  intros hs i e Hi. unfold hput_list, hclear_list.
  rewrite firstn_app, length_firstn, Nat.min_l, Nat.sub_diag, firstn_firstn, Nat.min_id by lia. cbn [firstn]. rewrite app_nil_r.
  f_equal. f_equal. rewrite skipn_app, length_firstn, Nat.min_l by lia. replace (S i - i)%nat with 1%nat by lia.
  rewrite skipn_firstn_comm. replace (i - S i)%nat with 0%nat by lia. cbn. reflexivity.
Qed.

(* ================================================================= *)
(** ** the tail: [a1115] .. ret, over ANY record (the destructor may have run before it) *)
(* ================================================================= *)
Definition hput_tail_postA (ra : word) (x3 x4 : word) (s0 s1 : word) (x16 x17 : word) (s2 s3 s4 s5 : word)
    (x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (vv : vmc) (slot kind p n : Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x10 x11 x12 x13 x14 x15 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5
                 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 64, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) /\ stk psegs m' lo sp.

Section Tail.
  Context {rc : runConstT}.

  Lemma dsl_hput_tailA : forall (RNG : footprint) (sp vA : Z) (vv : vmc) (slot kind p n lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j8 : list byte)
      (ra s0 s1 s2 s3 s4 s5 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA vv -> vmc_wf vv -> vA mod 8 = 0 -> amem_rng vA VSIZE -> mem_inv psegs m ->
    0 <= slot < 16 -> 0 <= kind < 2^31 -> zu64 p -> zu64 n ->
    stk psegs m lo (sp + -64) -> ATOP <= lo -> lo + 64 <= sp -> vA + VSIZE <= lo ->
    rw_cells psegs m (sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    shz0 psegs m vA VSIZE ->
    rng RNG lo (sp - lo) -> rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    evtF psegs RNG
      (hput_tail_postA ra x3 x4 s0 s1 x16 x17 s2 s3 s4 s5 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc sp vA vv slot kind p n
                       lo m)
      (MS (mkR (Z_to_bv 64 A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p) x10 x11 x12 x13
               x14 x15 x16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 slot) (Z_to_bv 64 SHB)
               x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_HPUT_RET) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros V WF AL VR MI SL HK Hp Hn ST LOA LO VLOW FR SZV0 FSTK FV FVS.
    unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof (amem_rng_bnd _ _ VR) as [VA0 VA47].
    pose proof (wf_h_len vv WF) as HL. pose proof HL as HL16. unfold NHANDLES in HL16.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64 + 64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    (* V's 81 zero shadow bytes, at the atom SV *)
    pose proof (nshz_alA vA 81 VA0 AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (shadow_topA vA 648 VR ltac:(lia)) as [SV0 SVT]. rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0 in SZV. rewrite N81 in SZV. rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    unfold shadow_of in SZV, FVS, SV0, SVT.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    assert (SVV : Z.shiftr vA 3 + SHB + 81 <= vA \/ vA + 648 <= Z.shiftr vA 3 + SHB)
      by (destruct (shadow_side2A vA 648 _ _ _ _ VR SV0 SVT SV0 SVT) as [[? ?]|[? ?]]; [left|right]; lia).
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    (* the slot out of the array *)
    pose proof (proj1 (VAT_hsplit psegs m vA vv HL) V) as (VLO & VH & VHI).
    destruct (nth_error (mv_h vv) (Z.to_nat slot)) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
    destruct (nth_error_split (mv_h vv) (Z.to_nat slot) _ NE) as (pre & post & SPLIT & LPRE).
    pose proof VH as VH0. rewrite SPLIT in VH0. apply (hcells_split3 psegs) in VH0. destruct VH0 as (VPRE & VE & VPOST).
    rewrite LPRE, Z2Nat.id in VE, VPOST by lia.
    destruct e as [[kj pj] nj]. unfold hcell in VE. remember (vA + 192 + 24 * slot) as hA eqn:EhA.
    pose proof (munch_refl [(hA, hA + 24); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    clear V VH.
    (* V's other chunks keep symbolic sizes: hidden from the walk kit, carried across by the munch at the end *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI.
    unfold A_HPUT_RET.
    (* slli a0,s4,3 ; slli s4,s4,5 ; sub ; add a0,s3,a0 ; addi a0,a0,192 *)
    zstep. zstep. zstep. rewrite (shl_mod64_small slot 5), (shl_mod64_small slot 3) by lia.
    replace (slot * 2^5 - slot * 2^3) with (24 * slot) by lia.
    zstep. zstep. replace (vA + 24 * slot + 192) with hA by lia.
    (* srl ; add ; lb shadow(h.kind) ; bnez *)
    zstep. zstep.
    assert (ESH : Z.shiftr hA 3 + SHB = SV + (24 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot) with (vA + 8 * (24 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH. shz_rd SZV (24 + 3 * slot).
    zstep. zstep. if_false.
    (* sw kind *)
    zstep.
    (* addi a1,a0,8 ; srl ; add ; lbu shadow(h.p) ; bnez *)
    zstep. zstep. zstep.
    assert (ESH8 : Z.shiftr (hA + 8) 3 + SHB = SV + (25 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot + 8) with (vA + 8 * (25 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH8. shz_rd SZV (25 + 3 * slot). zstep. zstep. if_false.
    (* sd p,8(a0) *)
    zstep.
    (* addi a0,a0,16 ; srl ; add ; lbu shadow(h.n) ; bnez *)
    zstep. zstep. zstep.
    assert (ESH16 : Z.shiftr (hA + 16) 3 + SHB = SV + (26 + 3 * slot)).
    { rewrite EhA. unfold id in ESV. rewrite ESV.
      replace (vA + 192 + 24 * slot + 16) with (vA + 8 * (26 + 3 * slot)) by lia. rewrite shr3_add by lia. ring. }
    rewrite ESH16. shz_rd SZV (26 + 3 * slot). zstep. zstep. if_false.
    (* sd n,0(a0) *)
    zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    (* epilogue ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evtF_done. unfold hput_tail_postA. do 10 eexists.
    split; [reflexivity|].
    split. { subst hA. exact MU. }
    split; [exact WM|]. split; [assumption|]. split; [| exact ST].
    assert (HL' : length (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n)) = NHANDLES)
      by (rewrite hput_list_length; [exact HL | lia]).
    lazymatch goal with |- VAT _ ?mx _ _ =>
      apply (proj2 (VAT_hsplit psegs mx vA (set_h vv (hput_list (mv_h vv) (Z.to_nat slot) (kind, p, n))) HL')) end.
    cbn [mv_h set_h]. rewrite SPLIT, <- LPRE, hput_list_at.
    split; [| split].
    - eapply rw_cells_transport; [exact VLO | exact MU | exact WM | cbn; lia].
    - apply (proj2 (hcells_split3 psegs _ (vA + 192) pre (kind, p, n) post)). rewrite LPRE, Z2Nat.id, <- EhA by lia.
      split; [| split].
      + eapply rw_cells_transport; [exact VPRE | exact MU | exact WM |].
        cbn; rewrite hcells_size, LPRE, Nat2Z.inj_mul, Z2Nat.id by lia; cbn; lia.
      + unfold hcell. match goal with H : rw_cells _ _ hA _ |- _ => exact H end.
      + (* V lies below the stack here (U's lay above it), so the chunk's end bound is needed *)
        assert (LP : Z.of_nat (length post) = 15 - slot)
          by (pose proof HL16 as H; rewrite SPLIT, length_app in H; cbn [length] in H; lia).
        eapply rw_cells_transport; [exact VPOST | exact MU | exact WM |].
        cbn; rewrite hcells_size, Nat2Z.inj_mul; cbn; lia.
    - eapply rw_cells_transport; [exact VHI | exact MU | exact WM | cbn; lia].
  Qed.
End Tail.

(* ================================================================= *)
(** ** the head: entry .. dsl_hclear, as a CPS segment with the destructor exits open *)
(* ================================================================= *)
(** what dsl_hput can write: the pc word, the slot, the stack from its frame down through __asan_memset's window, and
    that window's shadow *)
Definition hput_ws (vA slot sp : Z) : list (Z * Z) :=
  [(vA + 16, vA + 24); (vA + 192 + 24 * slot, vA + 192 + 24 * slot + 24); (sp - 4192, sp);
   (shadow_of (sp - 4192), shadow_of (sp - 4192) + Z.of_nat (nshz (sp - 4192) 4096))].

(* shadow facts survive a write set that misses their own shadow bytes *)
Lemma shz0_munch_out : forall W m m' P len, shz0 psegs m P len -> munch W m m' ->
  (forall x, shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> outside W x) -> shz0 psegs m' P len.
Proof.
  intros W m m' P len S M O. unfold shz0, u8ro in *. eapply bytes_at_munch; [exact S| exact M|].
  intros i Hi. rewrite repeat_length in Hi. apply O. lia.
Qed.

Lemma shz_munch_out : forall W m m' P len, 0 <= P -> 0 < len -> shz psegs m P len -> munch W m m' ->
  (forall x, shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> outside W x) -> shz psegs m' P len.
Proof.
  intros W m m' P len HP HL (r & L & S) M O. exists r. split; [exact L|]. unfold u8ro in *.
  eapply bytes_at_munch; [exact S| exact M|]. intros i Hi. apply O. rewrite (nshz_lenA P len r HP HL). lia.
Qed.

(* an object's shadow ends at or below the shadow of any 8-aligned address past it *)
Lemma shadow_end_le : forall a n b, 0 <= a -> 0 < n -> a + n <= b -> b mod 8 = 0 ->
  shadow_of a + Z.of_nat (nshz a n) <= shadow_of b.
Proof.
  intros a n b A N B M. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma hclear_list_wfA : forall hs i, Forall h_wf hs -> Forall h_wf (hclear_list hs i).
Proof.
  intros hs i WF. unfold hclear_list. apply Forall_app. split; [apply Forall_firstn'; exact WF|].
  constructor; [cbn; unfold zi31, zu64; lia|]. apply Forall_skipn'. exact WF.
Qed.

Lemma set_h_wfA : forall v hs, vmc_wf v -> length hs = NHANDLES -> Forall h_wf hs -> vmc_wf (set_h v hs).
Proof. intros v hs WF L Fa. destruct WF; split; cbn; assumption. Qed.

Section Head.
  Context {rc : runConstT}.
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  Variables (RNG : footprint)
            (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA : Z) (v : vmc) (payload : list byte) (kind p n lo : Z) (m : mem).
  Hypothesis PRE : u8_pre vA v payload.
  Hypothesis HK : 0 <= kind < 2^31.
  Hypothesis Hp : zu64 p.
  Hypothesis Hn : zu64 n.
  Hypothesis LOA : ATOP <= lo.
  Hypothesis LO : lo + 4192 <= sp.
  Hypothesis SP16 : sp mod 16 = 0.
  Hypothesis SP47 : sp <= 2 ^ 47.
  Hypothesis VLOW : vA + VSIZE <= lo.
  Hypothesis SEPP : mv_prog v + mv_prog_len v <= lo.
  Hypothesis PLP : 0 < mv_prog_len v.
  Hypothesis RT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m.
  Hypothesis SZV0 : shz0 psegs m vA VSIZE.
  Hypothesis SZP0 : shz psegs m (mv_prog v) (mv_prog_len v).
  Hypothesis VHU : vhull_ok RNG m vA.
  Hypothesis SZS : stk_shz0 psegs m (sp - 64) 4128.
  Hypothesis RV : amem_rng vA VSIZE.
  Hypothesis RP : amem_rng (mv_prog v) (mv_prog_len v).
  Hypothesis VIM : AddrA.img_hi <= vA.

  Definition hslot : Z := (u8_val v payload) mod 16.
  Definition hv1 : vmc := set_pc v (u8_pc v).
  (** the record dsl_hput leaves (whatever the victim was) *)
  Definition hvmc : vmc := set_h hv1 (hput_list (mv_h v) (Z.to_nat hslot) (kind, p, n)).

  Lemma hslot_range : 0 <= hslot < 16.
  Proof. unfold hslot. apply Z.mod_pos_bound. lia. Qed.

  (** the facts every exit carries: the payload, the runtime cells, the shadows, the write set so far *)
  Definition hput_inv (m' : mem) : Prop :=
    u8ro psegs m' (mv_prog v) payload /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m'
    /\ shz0 psegs m' vA VSIZE /\ shz psegs m' (mv_prog v) (mv_prog_len v) /\ stk_shz0 psegs m' (sp - 64) 4128
    /\ munch (hput_ws vA hslot sp) m m' /\ wmono psegs m m'.
  (** the memory dsl_hput returns with *)
  Definition hput_memA (m' : mem) : Prop :=
    VAT psegs m' vA hvmc /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ hput_inv m'.
  (** the memory at a destructor's entry: the slot cleared, dsl_hput's frame live *)
  Definition hput_dmemA (m' : mem) (j8 : list byte) : Prop :=
    VAT psegs m' vA (set_h hv1 (hclear_list (mv_h v) (Z.to_nat hslot))) /\ mem_inv psegs m'
    /\ stk psegs m' lo (sp + -64)
    /\ rw_cells psegs m' (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
    /\ hput_inv m'.

  (* a byte of the shadow band, of the runtime pages or of the payload, against a write set inside V and the stack *)
  Local Ltac out3 :=
    intros x Hx; pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & SEP'); pose proof hslot_range;
    pose proof RV as RV'; unfold amem_rng in RV'; pose proof (@ATOP_lo rc);
    unfold VH_OFF, VSIZE, SHB, HIGHMEM_LO, A_rt_pages in *; cbn [outside]; repeat split; try exact I; lia.
  Local Ltac sub3 := intros x Hx; unfold hput_ws, VH_OFF in *; cbn [outside] in Hx |- *; repeat split; try exact I; lia.

  Lemma out_W0 : forall x, SHB <= x < HIGHMEM_LO \/ A_rt_pages x \/ mv_prog v <= x < mv_prog v + mv_prog_len v ->
    outside [(vA + 16, vA + 24); (sp + -64, sp)] x.
  Proof. out3. Qed.
  Lemma out_K0 : forall x, SHB <= x < HIGHMEM_LO \/ A_rt_pages x \/ mv_prog v <= x < mv_prog v + mv_prog_len v ->
    outside [(vA + VH_OFF + 24 * hslot, vA + VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)] x.
  Proof. out3. Qed.
  Lemma out_T : forall x, SHB <= x < HIGHMEM_LO \/ A_rt_pages x \/ mv_prog v <= x < mv_prog v + mv_prog_len v ->
    outside [(vA + 192 + 24 * hslot, vA + 192 + 24 * hslot + 24); (sp - 64, sp)] x.
  Proof. out3. Qed.
  Lemma sub_W0 : sub_fp [(vA + 16, vA + 24); (sp + -64, sp)] (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_K0 : sub_fp [(vA + VH_OFF + 24 * hslot, vA + VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)]
                        (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_T : sub_fp [(vA + 192 + 24 * hslot, vA + 192 + 24 * hslot + 24); (sp - 64, sp)] (hput_ws vA hslot sp).
  Proof. sub3. Qed.
  Lemma sub_clr : sub_fp (hclear_ws (vA + VH_OFF + 24 * hslot) (sp + -64)) (hput_ws vA hslot sp).
  Proof.
    unfold hclear_ws. replace (sp + -64 - 4128) with (sp - 4192) by lia. sub3.
  Qed.

  Lemma hput_inv_m : u8ro psegs m (mv_prog v) payload -> hput_inv m.
  Proof.
    intros PB. split; [exact PB|]. split; [exact RT|]. split; [exact SZV0|]. split; [exact SZP0|]. split; [exact SZS|].
    split; [apply munch_refl | apply wmono_refl].
  Qed.

  (** across a write set that misses the shadow band, the runtime pages and the payload *)
  Lemma hput_inv_band : forall W m1 m2, hput_inv m1 -> munch W m1 m2 -> wmono psegs m1 m2 ->
    (forall x, SHB <= x < HIGHMEM_LO \/ A_rt_pages x \/ mv_prog v <= x < mv_prog v + mv_prog_len v ->
       outside W x) ->
    sub_fp W (hput_ws vA hslot sp) -> hput_inv m2.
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
  Lemma hput_inv_clr : forall m1 m2, hput_inv m1 -> munch (hclear_ws (vA + VH_OFF + 24 * hslot) (sp + -64)) m1 m2 ->
    wmono psegs m1 m2 -> stk_shz0 psegs m2 (sp + -64) 4128 -> hput_inv m2.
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
    - eapply rt_cellsA_munch; [exact RT1| exact MU| exact WM|]. intros x Hx. unfold A_rt_pages in Hx. apply WIN. cbn [outside].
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
  Lemma frame_k0 : forall m1 m2 cs, rw_cells psegs m1 (sp + -64) cs -> Z.of_nat (cells_size cs) = 64 ->
    munch [(vA + VH_OFF + 24 * hslot, vA + VH_OFF + 24 * hslot + 24); (sp + -64 - 32, sp + -64)] m1 m2 ->
    wmono psegs m1 m2 -> rw_cells psegs m2 (sp + -64) cs.
  Proof.
    intros m1 m2 cs FR CS MU WM. pose proof hslot_range. unfold VH_OFF, VSIZE in *.
    eapply rw_cells_transport; [exact FR| exact MU| exact WM|]. rewrite CS. cbn. lia.
  Qed.
  Lemma frame_clr : forall m1 m2 cs, rw_cells psegs m1 (sp + -64) cs -> Z.of_nat (cells_size cs) = 64 ->
    munch (hclear_ws (vA + VH_OFF + 24 * hslot) (sp + -64)) m1 m2 -> wmono psegs m1 m2 -> rw_cells psegs m2 (sp + -64) cs.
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
      evtF psegs RNG Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (ret_pc x1) fc None m' (seg_rom psegs)).
  Definition hput_kdtor (Q : machine_state -> Prop) (A p0 : Z) : Prop :=
    forall (m' : mem) (j8 : list byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      hput_dmemA m' j8 ->
      evtF psegs RNG Q (MS (mkR (Z_to_bv 64 A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 n) (Z_to_bv 64 p)
                                (Z_to_bv 64 p0) y11 y12 y13 y14 y15 y16 y17
                                (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 hslot) (Z_to_bv 64 SHB)
                                x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (Z_to_bv 64 A) fc None m' (seg_rom psegs)).

  (** at dsl_hclear's entry (ra = A_HPUT_RET, a0 = V, a1 = s4 = the slot), whichever way the operand read went:
      dsl_hclear_segA, each of its exits closed by the tail or handed to the caller *)
  Lemma hput_at_call : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z) (mc : mem) (j8 : list byte) (y12 y13 : word),
    nth_error (mv_h v) (Z.to_nat hslot) = Some (k0, p0, n0) ->
    VAT psegs mc vA hv1 -> mem_inv psegs mc -> stk psegs mc lo (sp + -64) ->
    rw_cells psegs mc (sp + -64) [CB 8 j8; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    hput_inv mc ->
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    (k0 <> 3 -> k0 <> 4 -> hput_kret Q) -> (k0 = 3 -> hput_kdtor Q A_DEFLATE_END p0) ->
    (k0 = 4 -> hput_kdtor Q A_INFLATE_END p0) ->
    evtF psegs RNG Q
      (MS (mkR (Z_to_bv 64 A_HPUT_RET) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 n) (Z_to_bv 64 p)
               (Z_to_bv 64 vA) (Z_to_bv 64 hslot) y12 y13 x14 x15 x16 x17
               (Z_to_bv 64 kind) (Z_to_bv 64 vA) (Z_to_bv 64 hslot) (Z_to_bv 64 SHB)
               x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HCLEAR) fc None mc (seg_rom psegs)).
  Proof.
    intros Q k0 p0 n0 mc j8 y12 y13 NTH V1 MI ST FR INV FSTK FIMG FV FVS0 KR KD KI.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    pose proof (wf_h_len v WF) as HL. pose proof hslot_range as SR.
    pose proof INV as (PB1 & RT1 & SZV1 & SZP1 & SZS1 & MUh & WMh).
    assert (VHU1 : vhull_ok RNG mc vA)
      by (pose proof VHU as [VW VR']; split; [unfold shw in *; eapply wr_at_transport; [exact VW| exact WMh] | exact VR']).
    eapply (dsl_hclear_segA MSETF Q RNG vA hslot (sp + -64) lo hv1 k0 p0 n0);
      try eassumption; try (unfold VSIZE in *; lia).
    all: try (unfold hv1; apply u8_wf; [exact WF | lia]).
    all: try (eapply rng_sub; [exact FSTK | lia | lia]).
    - (* exit 1: the slot was empty: the tail, then the return *)
      intros E0 m' y10 y11 y12' y13' y14 V' MU' WM' MI' ST'.
      pose proof (hput_inv_band _ _ _ INV MU' WM' out_K0 sub_K0) as INV'.
      pose proof INV' as (_ & _ & SZV2 & _ & _ & _ & _).
      pose proof (frame_k0 _ _ _ FR eq_refl MU' WM') as FR'.
      replace (ret_pc (Z_to_bv 64 A_HPUT_RET)) with (Z_to_bv 64 A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold A_HPUT_RET; [lia| reflexivity]).
      eapply evtF_cut.
      { eapply (dsl_hput_tailA RNG sp vA hv1 hslot kind p n lo m'); try eassumption; try (unfold VSIZE in *; lia).
        unfold hv1; apply u8_wf; [exact WF | lia]. }
      cbv beta. intros ms' P. unfold hput_tail_postA in P.
      destruct P as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m'' & -> & MU'' & WM'' & MI'' & V'' & ST'').
      eapply (KR ltac:(lia) ltac:(lia)).
      split; [| split; [exact MI''| split; [exact ST''|]]].
      + unfold hvmc, hv1 in *. cbn [mv_h set_pc] in V''. exact V''.
      + exact (hput_inv_band _ _ _ INV' MU'' WM'' out_T sub_T).
    - (* exit 2: a kind without destructor: the slot cleared, then the tail *)
      intros E1 E3 E4 m' y5 y6 y7 y10 y11 y12' y13' y14 y15 y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (hput_inv_clr _ _ INV MU' WM' SZS') as INV'.
      pose proof INV' as (_ & _ & SZV2 & _ & _ & _ & _).
      pose proof (frame_clr _ _ _ FR eq_refl MU' WM') as FR'.
      replace (ret_pc (Z_to_bv 64 A_HPUT_RET)) with (Z_to_bv 64 A_HPUT_RET)
        by (symmetry; apply ret_pc_even; unfold A_HPUT_RET; [lia| reflexivity]).
      assert (WF2 : vmc_wf (set_h hv1 (hclear_list (mv_h v) (Z.to_nat hslot)))).
      { apply set_h_wfA; [unfold hv1; apply u8_wf; [exact WF | lia]
                         | rewrite hclear_list_length; [exact HL | rewrite HL; unfold NHANDLES; lia]
                         | apply hclear_list_wfA; exact (wf_h v WF)]. }
      eapply evtF_cut.
      { eapply (dsl_hput_tailA RNG sp vA _ hslot kind p n lo m'); try eassumption; try (unfold VSIZE in *; lia). }
      cbv beta. intros ms' P. unfold hput_tail_postA in P.
      destruct P as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & m'' & -> & MU'' & WM'' & MI'' & V'' & ST'').
      eapply (KR E3 E4).
      split; [| split; [exact MI''| split; [exact ST''|]]].
      + unfold hvmc, hv1 in *. cbn [mv_h set_pc set_h] in V''.
        rewrite hput_after_hclearA in V'' by (rewrite HL; unfold NHANDLES; lia). exact V''.
      + exact (hput_inv_band _ _ _ INV' MU'' WM'' out_T sub_T).
    - (* exit 3: K_DEF *)
      intros E3 m' y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (hput_inv_clr _ _ INV MU' WM' SZS') as INV'.
      pose proof (frame_clr _ _ _ FR eq_refl MU' WM') as FR'.
      eapply (KD E3 m'). split; [exact V'| split; [exact MI'| split; [exact ST'| split; [exact FR'| exact INV']]]].
    - (* exit 4: K_INF *)
      intros E4 m' y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 y28 y29 y30 y31 HM.
      destruct HM as (V' & MU' & WM' & MI' & ST' & SZS').
      pose proof (hput_inv_clr _ _ INV MU' WM' SZS') as INV'.
      pose proof (frame_clr _ _ _ FR eq_refl MU' WM') as FR'.
      eapply (KI E4 m'). split; [exact V'| split; [exact MI'| split; [exact ST'| split; [exact FR'| exact INV']]]].
  Qed.

  Lemma dsl_hput_segA : forall (Q : machine_state -> Prop) (k0 p0 n0 : Z),
    VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> stk psegs m lo sp ->
    nth_error (mv_h v) (Z.to_nat hslot) = Some (k0, p0, n0) ->
    rng RNG lo (sp - lo) -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    (* the return (the slot was empty, or its kind has no destructor); deflateEnd's entry (K_DEF); inflateEnd's (K_INF) *)
    (k0 <> 3 -> k0 <> 4 -> hput_kret Q) -> (k0 = 3 -> hput_kdtor Q A_DEFLATE_END p0) ->
    (k0 = 4 -> hput_kdtor Q A_INFLATE_END p0) ->
    evtF psegs RNG Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 kind) (Z_to_bv 64 p) (Z_to_bv 64 n)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_DSL_HPUT) fc None m (seg_rom psegs)).
  Proof.
    intros Q k0 p0 n0 V PB MI ST NTH FSTK FIMG FV FVS FP FPS KR KD KI.
    pose proof FVS as FVS0.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *. unfold zu64 in Hp, Hn.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl.
    pose proof (wf_prog v WF) as Rpg. pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof hslot_range as SR.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (HLA : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (amem_rng_bnd _ _ RP) as [_ PB47]. pose proof (amem_rng_bnd _ _ RV) as [VA0 VA47].
    pose proof (u8_val_range v payload) as BR.
    pose proof RT as (SHB0 & _). pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
    (* V's 81 zero shadow bytes, the payload's shadow; every shadow lies in [SHB, HIGHMEM_LO) *)
    pose proof (nshz_alA vA 81 VA0 AL ltac:(lia)) as N81. change (8 * 81) with 648 in N81.
    change (Z.to_nat 81) with 81%nat in N81.
    pose proof (shadow_topA vA 648 RV ltac:(lia)) as [SV0 SVT].
    pose proof (shadow_topA (mv_prog v) (mv_prog_len v) RP PLP) as [SP0 SPT].
    rewrite N81 in SVT. change (Z.of_nat 81) with 81 in SVT.
    pose proof SZV0 as SZV. unfold shz0, VSIZE in SZV. rewrite N81 in SZV.
    rewrite N81 in FVS. change (Z.of_nat 81) with 81 in FVS.
    assert (HN81 : Z.of_nat (length (repeat (Z_to_bv 8 0) 81)) = 81) by (rewrite repeat_length; reflexivity).
    pose proof SZP0 as (r & LAST & SZU).
    pose proof (shz_len_divA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) as NBv.
    rewrite (nshz_lenA (mv_prog v) (mv_prog_len v) r ltac:(lia) PLP) in SPT, FPS.
    unfold shadow_of in SZV, SZU, FVS, FPS, SV0, SVT, SP0, SPT.
    pose proof (shadow_side2A vA 648 _ _ _ _ RV SV0 SVT SP0 SPT) as SVR.
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv. clear NBv.
    set (SV := Z.shiftr vA 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr vA 3 + SHB)) by reflexivity; clearbody SV.
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
      clearbody SPB.
    pose proof (munch_refl [(vA + 16, vA + 24); (sp - 64, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* the payload as it is at entry, hidden from the walk kit (the exits' facts start from m) *)
    assert (PB0 : id (u8ro psegs m (mv_prog v) payload)) by exact PB.
    vat_open V.
    unfold A_DSL_HPUT.
    (* add sp,-64 ; sd ra,56 ; sd s0 .. s5 *)
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* mv s0,a3 ; mv s1,a2 ; auipc ; ld GOT ; ld s5 = shadow base ; mv s3,a0 *)
    zstep. zstep. zstep. zstep. zstep. zstep.
    clear GOT SHV.
    (* addi a0,a0,16 ; srl ; add ; lbu shadow(V+16) ; bnez *)
    zstep. zstep. zstep. vsh vA 16 SV ESV. shz_rd SZV 2. zstep. zstep. if_false.
    (* mv s2,a1 ; addi a1,s3,32 ; srl ; add ; lbu shadow(V+32) ; bnez *)
    zstep. zstep. zstep. zstep. vsh vA 32 SV ESV. shz_rd SZV 4. zstep. zstep. if_false.
    (* ld frame_end ; ld pc ; bgeu pc,frame_end *)
    zstep. zstep. zstep.
    destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
    - (* a byte is left in the frame (dsl_u8, inlined) *)
      brF_f KB. clear KB.
      (* srl a3,s3,3 ; add ; lbu shadow(V) ; bnez *)
      zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
      shz_rd SZV 0. fix0. zstep. zstep. if_false.
      (* lbu shadow(V+16) again ; bnez *)
      shz_rd SZV 2. zstep. zstep. if_false.
      (* ld prog ; addi a3,a1,1 ; sd pc+1 ; add prog+pc ; srl ; add *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* lb shadow(prog+pc) ; bnez: the operand byte is addressable *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
          by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                    SZPc ltac:(lia)) as (ks & RDP & AOK) end.
      unfold shadow_of in RDP. clear SZPc.
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
      { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia).
        assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia).
        lia. }
      zstep.
      (* the slot from the byte b, and V with pc advanced *)
      destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB).
      pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB.
      pose proof (bv_unsigned_in_range 8 b) as RBb. unfold bv_modulus in RBb. change (2 ^ Z.of_N 8) with 256 in RBb.
      assert (HS : bv_unsigned b mod 16 = hslot).
      { unfold hslot, u8_val. replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT).
        rewrite ZB. reflexivity. }
      destruct (Z.eqb_spec ks 0) as [K0|KN].
      + (* a whole granule: shadow byte 0 *)
        subst ks. zstep. if_false.
        (* lbu a0,0(prog+pc) ; andi s4,a0,15 ; j ; mv a0,s3 ; mv a1,s4 ; jal dsl_hclear *)
        zstep. zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. rewrite HS.
        zstep. zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (V1 : VAT psegs mx vA hv1)
            by (unfold hv1, u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT);
                cbv beta iota; vat_close; exact V) end.
        change (Z_to_bv 64 (addr! (AddrA.f_dsl_hput + 0xc4))) with (Z_to_bv 64 A_HPUT_RET). change (Z_to_bv 64 AddrA.f_dsl_hclear) with (Z_to_bv 64 A_DSL_HCLEAR).
        eapply (hput_at_call Q k0 p0 n0); try eassumption.
        exact (hput_inv_band _ m _ (hput_inv_m PB0) MU WM out_W0 sub_W0).
      + (* the last, partial granule: bnez taken, then (x & 7) < k *)
        assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
        rewrite (sxb_small ks) by lia.
        zstep. brF_t K3'. clear K3'.
        (* andi a2,a0,7 ; blt a2,a1 (taken) *)
        zstep. zstep.
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
        zstep. zstep. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. rewrite HS.
        zstep. zstep. zstep. zstep.
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
          assert (V1 : VAT psegs mx vA hv1)
            by (unfold hv1, u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; exact LT);
                cbv beta iota; vat_close; exact V) end.
        change (Z_to_bv 64 (addr! (AddrA.f_dsl_hput + 0xc4))) with (Z_to_bv 64 A_HPUT_RET). change (Z_to_bv 64 AddrA.f_dsl_hclear) with (Z_to_bv 64 A_DSL_HCLEAR).
        eapply (hput_at_call Q k0 p0 n0); try eassumption.
        exact (hput_inv_band _ m _ (hput_inv_m PB0) MU WM out_W0 sub_W0).
    - brF_t KB. clear KB.
      (* li s4,0 ; mv a0,s3 ; mv a1,s4 ; jal dsl_hclear *)
      zstep. zstep. zstep. zstep.
      assert (HS0 : hslot = 0).
      { unfold hslot, u8_val. replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE).
        reflexivity. }
      replace (Z_to_bv 64 0) with (Z_to_bv 64 hslot) by (rewrite HS0; reflexivity).
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        assert (V1 : VAT psegs mx vA hv1)
          by (unfold hv1, u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; exact GE);
              cbv beta iota; vat_close; exact V) end.
      change (Z_to_bv 64 (addr! (AddrA.f_dsl_hput + 0xc4))) with (Z_to_bv 64 A_HPUT_RET). change (Z_to_bv 64 AddrA.f_dsl_hclear) with (Z_to_bv 64 A_DSL_HCLEAR).
      eapply (hput_at_call Q k0 p0 n0); try eassumption.
      exact (hput_inv_band _ m _ (hput_inv_m PB0) MU WM out_W0 sub_W0).
  Qed.
End Head.
