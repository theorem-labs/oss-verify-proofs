(*                       r2 PLAIN ARM 8, THE ARM's OWN INLINED COPY OF dsl_hset (K_DEF),                 11-15 text
   D17b/DP/Sp/P_dhdrO_scan.v (hsetP_f40_loop, hsetP_f40;       ) to the r2 pin, symbol plus offset only.
   r2 listing (                            ):
     +0xf94 lw a3,-16(a1) ; li a4,3 ; bne a3,a4,+0xfac ; ld a3,-8(a1) ; bne a3,s4,+0xfac ; j +0x3270 ;
     +0xfac add a2,a2,-1 ; add a1,a1,24 ; bnez a2,+0xf94 ; j +0x3274
     +0x3270 sd a0,0(a1) ; +0x3274 li s8,1 ; (falls into) +0x3278 = P8_GRANT
   PTR = a1, NVAL = a0, CNT = a2, T = a3, KREG = a4, OLD = s4 [11-15: s5]; s8 := 1 on both exits [11-15: s4].
   Closed lemmas, no Section, no hypothesis. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8M_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState KitFacts VmCells VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Site_f94.
  Lemma hsetP_f94_loop : forall (k j : nat) (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (16 - j = k)%nat -> (j < 16)%nat -> vmc_wf v -> hset_updP (firstn j (mv_h v)) 3 old old n = None ->
    rw_cells psegs m vA (vcells_lo v) -> rw_cells psegs m (vA + 192) (hcells (mv_h v)) -> rw_cells psegs m (vA + 576) (vcells_hi v) ->
    mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 old) x21 x22 x23 (Z_to_bv 64 1) x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P8_GRANT) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208 + 24 * Z.of_nat j)) (Z_to_bv 64 (16 - Z.of_nat j)) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 old) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P8_LOOP) fc None m (seg_rom psegs)).
  Proof using Type.
    induction k as [|k IH]; intros j Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      Hk Hj WF NONE VLO VH VHI MI HO HN VP VB K; [lia|].
    unfold P8_LOOP, P8_GRANT in *. unfold VSIZE in VB.
    pose proof (wmono_refl psegs m) as WM.
    destruct (hslot_open m vA v j WF Hj VH) as (pre & post & kj & pj & nj & SPLIT & LPRE & Wk & Wp & Wn & VPRE & VE & VPOST).
    destruct (firstn_split_at (mv_h v) pre post (kj, pj, nj) SPLIT) as [FJ FJ1]. rewrite LPRE in FJ, FJ1. rewrite FJ in NONE.
    remember (vA + 192 + 24 * Z.of_nat j) as hA eqn:EhA.
    replace (vA + 208 + 24 * Z.of_nat j) with (hA + 16) by lia.
    pose proof (munch_refl [(hA + 16, hA + 24)] m) as MU.
    (* the shared continuation at +0xfac: slot j missed *)
    assert (NEXT : forall x13' x14' : word, ((kj =? 3) && (pj =? old))%bool = false ->
      evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (hA + 16)) (Z_to_bv 64 (16 - Z.of_nat j)) x13' x14' x15 x16 x17 x18 x19 (Z_to_bv 64 old) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xfac))) fc None m (seg_rom psegs))).
    { intros x13' x14' MISS.
      pose proof (hset_updP_snoc_none pre (kj, pj, nj) 3 old old n NONE MISS) as NONE1. rewrite <- FJ1 in NONE1.
      (* add a2,-1 ; add a1,24 ; bnez a2 *)
      zstep. zstep. zstep.
      destruct (Nat.eq_dec j 15) as [J15|JLT].
      - br_f K9. try clear K9.
        (* j +0x3274 ; li s8,1 *)
        zstep. zstep.
        apply K; [apply munch_refl| exact WM| exact MI|]. eapply hslot_close_miss; [exact WF| rewrite J15 in NONE1; exact NONE1| exact VLO| exact VH| exact VHI].
      - br_t K9. try clear K9.
        replace (hA + 40) with (vA + 208 + 24 * Z.of_nat (S j)) by lia.
        replace (16 - Z.of_nat j + -1) with (16 - Z.of_nat (S j)) by lia.
        eapply (IH (S j)); try first [exact WF| exact NONE1| exact VLO| exact VH| exact VHI| exact MI| exact K| lia| unfold VSIZE; lia]. }
    (* lw a3,-16(a1) ; li a4,3 ; bne a3,a4 *)
    zstep. rewrite (sx32_small kj) by lia.
    zstep. zstep.
    destruct (Z.eq_dec kj 3) as [EK|NK].
    2: { br_t K1. try clear K1. apply NEXT. replace (kj =? 3) with false by (symmetry; apply Z.eqb_neq; exact NK). reflexivity. }
    br_f K1. try clear K1.
    (* ld a3,-8(a1) ; bne a3,s4 *)
    zstep. zstep.
    destruct (Z.eq_dec pj old) as [EP|NP].
    2: { br_t K2. try clear K2. apply NEXT. replace (pj =? old) with false by (symmetry; apply Z.eqb_neq; exact NP). rewrite Bool.andb_false_r. reflexivity. }
    br_f K2. try clear K2. subst kj pj.
    (* j +0x3270 ; sd a0,0(a1) ; li s8,1: the rest of V kept boxed so the store's step transports only slot j *)
    pose proof (conj VLO (conj VPRE (conj VPOST VHI))) as KEEP. clear VLO VPRE VPOST VHI VH.
    zstep. zstep. zstep.
    destruct KEEP as (VLO & VPRE & VPOST & VHI).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegs mx hA _ |- _ => rename H into VE' end | idtac "noVE"];
      first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU' end | idtac "noMU"];
      first [lazymatch goal with H : wmono psegs m mx |- _ => rename H into WM' end | idtac "noWM"];
      first [lazymatch goal with H : mem_inv psegs mx |- _ => rename H into MI' end | idtac "noMI"]
    end.
    apply K; [eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia| exact WM'| exact MI'|].
    subst hA. eapply (hslot_close_hit m _ vA v j pre post 3 old n nj); try eassumption.
    all: try (unfold VSIZE; lia).
    all: eapply munch_weaken; [| exact MU']; unfold sub_fp; intros a Ha; cbn [outside] in Ha |- *; lia.
  Qed.

  (** THE K_DEF COPY at +0xf94, from its loop head with j = 0 *)
  Lemma hsetP_f94 : forall (Q : machine_state -> Prop) (vA : Z) (v : vmc) (old n : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> mem_inv psegs m -> 0 <= old < 2^64 -> 0 <= n < 2^64 -> 0 < vA -> vA + VSIZE <= 2^64 ->
    (forall (y11 y12 y13 y14 : word) (m' : word -> option BvBase.byte),
       munch [(vA + 192, vA + 576)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> VAT psegs m' vA (hset_vmcP v 3 old old n) ->
       evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) y11 y12 y13 y14 x15 x16 x17 x18 x19 (Z_to_bv 64 old) x21 x22 x23 (Z_to_bv 64 1) x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 P8_GRANT) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) (Z_to_bv 64 (vA + 208)) (Z_to_bv 64 16) x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 old) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P8_LOOP) fc None m (seg_rom psegs)).
  Proof using Type.
    intros Q vA v old n m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 V WF MI HO HN VP VB K.
    destruct (proj1 (VAT_hsplit psegs m vA v (wf_h_len v WF)) V) as (VLO & VH & VHI).
    replace (vA + 208) with (vA + 208 + 24 * Z.of_nat 0) by lia.
    change (Z_to_bv 64 16) with (Z_to_bv 64 (16 - Z.of_nat 0)).
    apply (hsetP_f94_loop 16 0 Q vA v old n m F fc); [reflexivity| lia| exact WF| reflexivity| exact VLO| exact VH| exact VHI| exact MI| exact HO| exact HN| exact VP| exact VB| exact K].
  Qed.
End Site_f94.
