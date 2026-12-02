(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (                    ,                    ,            's APPROVAL       ; retarget          ,          
   a6ae4f0b): PATHS ONLY. retarget_r5 found no literal of the old image (its .rt output was byte-identical); namecheck /
   decscan / codebound clean; addr-audit v3 OK. dsl_fill is BYTE-EQUAL to 11-15 on the AU pin (                    
   asan-ubsan dsl_fill      ). D17b.DU.Sp.H_fill stays (placed in      ; image-free uses only: fb_list, fb_last, xs_eq,
   le1_fill, xorshift_next_range, set_rng_wf, upd_at_app). NOTE ON A NAME: AddrAU.a___asan_memcpy_2 below is NOT memcpy:
   it is the .got slot that holds d___asan_shadow_memory_dynamic_address (AddrAU's datum comment 38ab0d..., =        ),
   the cell dsl_fill loads the shadow base's address from; the walk's load checks it. Nothing else differs. *)
(*                             (      ): over                                                               1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        DRAFT (          ;             's seat s3, lent to the Both/ layer; walker-3): the WALK of dsl_fill on the
   both image, a NEW text of the both layer (no ASan text of this name): the statement [dsl_fill_specA] and its
   proof. The statement's pieces (the entry constant A_DSL_FILLF, the write set fillWA, the post dsl_fill_postA) are
   in Both/DUA/Sp/A_fillF.v. The statement is ROW 1 of                            , written here with WHOLE paths.
   TWO TEMPLATES (the layer's rule 11): DU/Sp/H_fill.dsl_fill_spec / fill_loop give the content (the bytes fb_list
   and the last rng word fb_last; the xorshift and byte lemmas xs_eq, le1_fill; the head-recursive done / rest
   invariant) and the two UBSan checks' "not taken"; DUA/Sp/A27_fillA.a27A_floop (the inline ASan loop this function
   replaces) gives the footprint form and the shadow reasoning (V's rng field behind its shadow byte each round, the
   destination byte's shadow with the partial granule out of line, the shadow facts carried over the stores by the
   munch).
   THE BOTH CODE, by the listing (                                          l.92697-     ):
     +0x00 add sp,-16 ; sd ra,8(sp) ; +0x08 beqz a2 -> +0xb0                          nb = 0: nothing to do
     +0x0c and a3,a0,7 ; bnez -> unimp                                                UBSan check 1: V 8-aligned
     +0x14 li a4,0 ; auipc ; ld a3 (the shadow base's GOT cell) ; add a0,a0,168 ; ld a5,(a3) ; not a6,a1
     +0x2c lui a3 ; srl a7,a0,3 ; add a7,a7,a5 ; add t0,a3,-739 ; mv a3,a1           shadow(V+168) ; 0x4f6cdd1d
     +0x40 lbu t1,(a7) ; bnez -> report                                               LOOP: shadow(V+168)
     +0x48 ld t1,(a0) ; srl ; xor ; sll ; xor ; srl ; xor ; sd t1,(a0)                xorshift, the rng word stored
     +0x68 bltu a6,a4 -> unimp                                                        UBSan check 2: q + i no wrap
     +0x6c srl t2,a3,3 ; add t2,t2,a5 ; lb t2,(t2) ; bnez -> +0xa0                    the byte's shadow
     +0x7c mul t1,t1,t0 ; add a4,1 ; add a2,-1 ; add a3,1 ; srl t1,24 ; sb t1,(a1) ; add a1,1 ; bnez a2 -> +0x40
     +0x9c j +0xb0 ; +0xa0 and t3,a3,7 ; blt t3,t2 -> +0x7c ; (else report)
     +0xb0 ld ra,8(sp) ; add sp,16 ; ret *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.   (* lts_land7, sxb_small, shr3_lit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.          (* shz0_munch, shz_munch (qualified) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_fillF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* the loop's head (+ 0x40) and the exit (+ 0xb0: ld ra ; add sp,16 ; ret) *)
Definition A_FILL_L : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fill + 0x40)).
Definition A_FILL_X : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fill + 0xb0)).

(* A CALLER's LEMMA (ROW 1, difference 6): the contract asks the shadow fact over exactly the bytes it fills. A caller
   that fills a part [P', P' + len') of a block [P, P + len) whose shadow fact it holds gets the part's fact here.
   Image-free but for the segments. (The same fact stands as a local lemma in Both/DUA/Zi/A_uwbodyF.v; this text
   does not stand on the Zi cone, so it carries its own, under its own name.) *)
Lemma fill_shz_sub : forall (m : word -> option byte) (P len P' len' : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len ->
  0 <= P -> P <= P' -> 0 < len' -> P' + len' <= P + len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P' len'.
Proof.
  intros m P len P' len' (r & RL & U) P0 L1 L2 L3.
  set (g0 := Z.shiftr P 3). set (gl := Z.shiftr (P + len - 1) 3).
  set (g0' := Z.shiftr P' 3). set (gl' := Z.shiftr (P' + len' - 1) 3).
  assert (EQ : g0 = P / 8 /\ gl = (P + len - 1) / 8 /\ g0' = P' / 8 /\ gl' = (P' + len' - 1) / 8).
  { subst g0 gl g0' gl'. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. repeat split. }
  destruct EQ as (E0 & El & E0' & El').
  assert (M1 : g0 <= g0') by (rewrite E0, E0'; apply Z.div_le_mono; lia).
  assert (M2 : gl' <= gl) by (rewrite El, El'; apply Z.div_le_mono; lia).
  assert (M3 : g0' <= gl') by (rewrite E0', El'; apply Z.div_le_mono; lia).
  assert (NL : Z.of_nat (nshz P len) = gl - g0 + 1) by (unfold nshz; fold g0 gl; rewrite Z2Nat.id; lia).
  assert (NL' : Z.of_nat (nshz P' len') = gl' - g0' + 1) by (unfold nshz; fold g0' gl'; rewrite Z2Nat.id; lia).
  exists (if gl' =? gl then r else 0). split.
  - destruct (Z.eqb_spec gl' gl) as [Eg|Eg]; [| left; reflexivity].
    destruct RL as [R0|(R1 & R2)]; [left; exact R0| right; split; [exact R1|]].
    rewrite El, El' in Eg. Z.div_mod_to_equations. lia.
  - unfold u8ro, shadow_of in *. destruct U as (UA & UL & UB).
    unfold shz_bytes in *. rewrite length_app, repeat_length in UL. cbn [length] in UL.
    split; [lia|]. split.
    { rewrite length_app, repeat_length. cbn [length]. lia. }
    intros i Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    replace (Z.shiftr P' 3 + SHB + Z.of_nat i) with (Z.shiftr P 3 + SHB + Z.of_nat (Z.to_nat (g0' - g0) + i)) by (fold g0 g0'; lia).
    rewrite (UB (Z.to_nat (g0' - g0) + i)%nat) by (rewrite length_app, repeat_length; cbn [length]; lia).
    assert (HN : (Nat.pred (nshz P len) = Z.to_nat (gl - g0))%nat) by lia.
    assert (HN' : (Nat.pred (nshz P' len') = Z.to_nat (gl' - g0'))%nat) by lia.
    rewrite HN, HN'.
    destruct (Nat.lt_ge_cases i (Z.to_nat (gl' - g0'))) as [Li|Li].
    + rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite nth_error_app1 by (rewrite repeat_length; lia).
      rewrite !nth_error_repeat by lia. reflexivity.
    + assert (Ei : i = Z.to_nat (gl' - g0')) by lia. subst i.
      rewrite (nth_error_app2 (repeat (Z_to_bv 8 0) (Z.to_nat (gl' - g0')))) by (rewrite repeat_length; lia).
      rewrite repeat_length, Nat.sub_diag. cbn [nth_error].
      destruct (Z.eqb_spec gl' gl) as [Eg|Eg].
      * rewrite nth_error_app2 by (rewrite repeat_length; lia). rewrite repeat_length.
        replace (Z.to_nat (g0' - g0) + Z.to_nat (gl' - g0') - Z.to_nat (gl - g0))%nat with 0%nat by lia. reflexivity.
      * rewrite nth_error_app1 by (rewrite repeat_length; lia). rewrite nth_error_repeat by lia. reflexivity.
Qed.

Section FillA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (* THE LOOP from round [i] of [nb] (k = nb - i rounds left), the bytes written so far [done], the rest [rest];
     the continuation holds at the exit. The stack fact rides along (the stepper keeps it over the stores); the
     shadow facts are re-made at each round's memory from the munch. *)
  Lemma fill_loopA : forall (k : nat) (Qp : machine_state -> Prop)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (spf lo vA qA nb i : Z)
      (done rest : list byte) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    vA mod 8 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8arr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA (done ++ rest) ->
    0 < qA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= qA ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= qA) ->
    Z.of_nat k = nb - i -> 0 <= i < nb -> length done = Z.to_nat i -> Z.of_nat (length (done ++ rest)) = nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo spf ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG qA nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of qA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz qA nb)) ->
    (forall (m' : word -> option byte) (y6 y7 y11 y13 y14 y28 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last k (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v))) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' qA
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat nb)
            (done ++ map (Z_to_bv 8)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list k
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v)))] ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(vA + 168, vA + 176); (qA, qA + nb)] m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo spf ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Qp
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 (Z_to_bv 64 1332534557) y6 y7 x8 x9
               (Z_to_bv 64 (vA + 168)) y11 (Z_to_bv 64 0) y13 y14
               (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (18446744073709551615 - qA))
               (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 21))
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 x29 x30 x31)
            F (Z_to_bv 64 A_FILL_X) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Qp
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 spf) x3 x4 (Z_to_bv 64 1332534557) x6 x7 x8 x9
            (Z_to_bv 64 (vA + 168)) (Z_to_bv 64 (qA + i)) (Z_to_bv 64 (nb - i)) (Z_to_bv 64 (qA + i)) (Z_to_bv 64 i)
            (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 (18446744073709551615 - qA))
            (Z_to_bv 64 (Z.shiftr vA 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 21))
            x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 A_FILL_L) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros AL VIM RV V WF MI QA Q0 QAM QIM SEP KE IR LD LDR ST SZV SZQ FV FVS FQ FQS K; [lia|].
    unfold A_FILL_L, A_FILL_X in *. unfold VSIZE in *.
    pose proof (wf_rng v WF) as RR. unfold zu64 in RR.
    pose proof (munch_refl [(vA + 168, vA + 176); (qA, qA + nb)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
    assert (N81 : nshz vA 648 = 81%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((vA + 648 - 1) / 8 - vA / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity. }
    pose proof FVS as FVS0. pose proof FQS as FQS0.
    pose proof SZV as SZV'. unfold shz0 in SZV'. rewrite N81 in SZV'. unfold shadow_of in SZV'.
    rewrite N81 in FVS. unfold shadow_of in FVS, FQS. change (Z.of_nat 81) with 81 in FVS.
    (* the shadow facts ride through the stores by MU *)
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 168, vA + 176); (qA, qA + nb)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZQh : id (shz psegs m qA nb)) by exact SZQ. clear SZQ.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV. clear SZV.
    rewrite length_app in LDR.
    vat_open V.
    (* +0x40 lbu t1 = shadow(V+168) ; +0x44 bnez (not taken) *)
    shz_rd SZV' 21. zstep. zstep. if_false. clear SZV'.
    (* +0x48 ld t1 rng ; srl ; xor ; sll ; xor ; srl ; xor ; +0x64 sd rng *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite (xs_eq (mv_rng v)) by lia.
    pose proof (xorshift_next_range (mv_rng v) RR) as XR.
    set (x' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.xorshift_next (mv_rng v)) in *.
    zstep.
    (* +0x68 bltu a6,a4 -> unimp: UBSan check 2, never *)
    zstep. brF_f K0. clear K0.
    (* +0x6c srl t2,a3,3 ; +0x70 add t2,t2,a5 *)
    zstep. zstep.
    (* +0x74 lb t2 = shadow(q + i): q's shadow facts at the current memory, then the read *)
    lazymatch goal with M : munch _ m ?mf |- _ =>
      assert (SZQf : shz psegs mf qA nb)
        by (unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
            [| | | exact BAND| exact SZQh| exact M]; clear - QB47 IR; lia) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegs mc qA nb (qA + i) ltac:(clear - QB47 IR; lia) ltac:(clear - QB47 IR; lia)
                  ltac:(clear - QB47 IR; lia) SZQf ltac:(clear - QB47 IR; lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZQf.
    assert (QSin : Z.shiftr qA 3 + SHB <= Z.shiftr (qA + i) 3 + SHB
                   /\ Z.shiftr (qA + i) 3 + SHB + 1 <= Z.shiftr qA 3 + SHB + Z.of_nat (nshz qA nb)).
    { clear - QB47 IR. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (qA / 8 <= (qA + i) / 8) by (apply Z.div_le_mono; lia).
      assert ((qA + i) / 8 <= (qA + nb - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
    set (QS := Z.shiftr (qA + i) 3 + SHB) in *.
    set (SQB := Z.shiftr qA 3 + SHB) in *. set (NQB := Z.of_nat (nshz qA nb)) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    zstep.
    destruct (Z.eqb_spec ks 0) as [KS0|KSN].
    (* a whole granule: shadow byte 0, +0x78 bnez not taken ; +0x7c mul *)
    1: (subst ks; zstep; if_false; zstep).
    (* the last, partial granule: bnez taken ; +0xa0 and t3,a3,7 ; +0xa4 blt t3,t2 back to the mul *)
    2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_t K3; clear K3;
        zstep; zstep;
        rewrite (lts_land7 (qA + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
        zstep).
    (* +0x80 add a4,1 ; +0x84 add a2,-1 ; +0x88 add a3,1 ; +0x8c srl t1,24 *)
    all: zstep; zstep; zstep; zstep.
    (* +0x90 sb byte -> q + i : a symbolic-index store into the bytes *)
    all: pose proof (u8arr_store_ok psegs _ _ _ i (wa (qA + i)) QA ltac:(rewrite length_app; lia) ltac:(f_equal; lia)) as SOK.
    all: zstep; rewrite (le1_fill x') by lia.
    all: pose proof (u8arr_write psegs _ _ _ i (Z_to_bv 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.fill_byte x')) QA
                       ltac:(rewrite length_app; lia)) as QA2; clear QA; store_done; try clear SOK.
    all: destruct rest as [|x0 rest']; [cbn [length] in LDR; lia|].
    all: replace (Z.to_nat i) with (length done) in QA2 by lia; rewrite upd_at_app in QA2.
    (* +0x94 add a1,1 ; +0x98 bnez a2 *)
    all: zstep; zstep.
    all: destruct (Z.eq_dec (nb - i) 1) as [LAST|MORE].
    (* the last round: bnez not taken ; +0x9c j +0xb0 *)
    1,3: brF_f Br; clear Br; zstep; assert (k = 0%nat) by lia; subst k; cbn [fb_last fb_list map] in K;
         replace (nb - i + -1) with 0 by lia;
         destruct rest' as [|? ?]; [| cbn [length] in LDR; lia];
         pose proof (rw_cells_of_u8arr _ _ _ _ QA2) as QC2; rewrite length_app in QC2; cbn [length] in QC2;
         replace (length done + 1)%nat with (Z.to_nat nb) in QC2 by lia;
         eapply K; [unfold set_rng; vat_close; exact V| exact QC2| exact MU| exact WM| exact MI| exact ST].
    (* another round *)
    all: brF_t Br; clear Br.
    all: replace (qA + i + 1) with (qA + (i + 1)) by lia; replace (nb - i + -1) with (nb - (i + 1)) by lia.
    all: eapply (IH Qp RNG spf lo vA qA nb (i + 1)
                   (done ++ [Z_to_bv 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.fill_byte x')]) rest'
                   (set_rng v x'));
           [ exact AL | exact VIM | exact RV | unfold set_rng; vat_close; exact V | apply set_rng_wf; [exact WF| lia]
           | exact MI | rewrite <- app_assoc; cbn [app]; exact QA2 | exact Q0 | exact QAM | exact QIM | exact SEP
           | lia | lia | rewrite length_app; cbn [length]; lia
           | rewrite <- app_assoc; cbn [app]; rewrite length_app; cbn [length] in LDR |- *; lia
           | exact ST
           | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
               [| | | exact BAND| exact SZVh| exact MU]; unfold VSIZE; lia
           | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
               [| | | exact BAND| exact SZQh| exact MU]; lia
           | exact FV | exact FVS0 | exact FQ | exact FQS0 |].
    all: intros m' y6 y7 y11 y13 y14 y28; cbn [fb_last fb_list map] in K; specialize (K m' y6 y7 y11 y13 y14 y28);
         cbn [mv_rng set_rng].
    all: intros V' BS' MU' WM' MI' ST'; eapply K; [| | | | exact MI'| exact ST'].
    all: try (unfold set_rng in V' |- *; vmcbn_in V'; exact V').
    all: try (rewrite <- app_assoc in BS'; exact BS').
    all: try (eapply munch_trans; [exact MU| exact MU']).
    all: try (eapply wmono_trans; [exact WM| exact WM']).
  Qed.

  (* THE STATEMENT (ROW 1 of                            ): every name of another text by its whole path *)
  Lemma dsl_fill_specA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp vA : Z)
      (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (qA nb : Z) (junk : list byte) (lo : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* V: its cells, well formed, 8-aligned, in high memory above the image, its shadow zero *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA v ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc_wf v ->
    vA mod 8 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    (* the nb bytes at qA: writable, apart from V; their address facts and shadow only when there is a byte *)
    0 <= nb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat nb) junk] ->
    (qA + nb <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= qA) ->
    (0 < nb ->
     0 < qA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng qA nb
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= qA
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m qA nb) ->
    (* the machine: memory, the stack with room for the 16-byte frame, the shadow base *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp ->
    lo + 16 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo ->
    (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - 16) ->
    (sp <= qA \/ qA + nb <= sp - 16) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA)
      (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    (0 < nb ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG qA nb
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of qA)
          (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz qA nb))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA
         x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 F fc x1 sp vA v qA nb lo m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA)
            (Z_to_bv 64 qA) (Z_to_bv 64 nb) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.A_DSL_FILLF) fc None m
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until x31. intros V WF AL RV VIM SZV NB0 QC SEPQ QF MI ST LO LOA SEPV SEPS SHB0 FSTK FIMG FV FVS FQF.
    unfold VSIZE in *.
    pose proof (@ATOP_lo rc) as ALO.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    assert (VB47 : 0 <= vA /\ vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (LJ : length junk = Z.to_nat nb) by (destruct QC as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
    pose proof (rw_cells_bound _ _ _ _ QC) as QB. cbn [cells_size csize Nat.add] in QB.
    assert (Hn' : 0 <= nb < 2^64) by lia.
    pose proof SHB0 as [GOT SHV].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT,
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in GOT, SHV.
    (* the facts the post keeps, at the entry memory: remade at the last memory from the munch *)
    assert (SHBh : id (shbase_ok psegs m)) by exact SHB0.
    assert (SZVh : id (shz0 psegs m vA 648)) by exact SZV.
    assert (BANDW : forall x, SHB <= x < HIGHMEM_LO -> outside (fillWA sp vA qA nb) x).
    { intros x Hx. unfold fillWA. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *.
      destruct (Z_lt_le_dec 0 nb) as [NP|NZ];
        [destruct (QF NP) as (_ & QAM & _ & _); unfold amem_rng, SHB, HIGHMEM_LO in QAM|];
        repeat split; try exact I; lia. }
    pose proof (munch_refl (fillWA sp vA qA nb) m) as MU. pose proof (wmono_refl psegs m) as WM. unfold fillWA in MU.
    vat_open V.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.A_DSL_FILLF.
    (* +0x00 add sp,-16 ; +0x04 sd ra,8(sp) *)
    zstep. carve_frame 16%nat ST. zstep.
    (* +0x08 beqz a2 *)
    zstep.
    destruct (Z.eq_dec nb 0) as [N0|NP].
    - (* nothing to fill: +0xb0 ld ra ; add sp,16 ; ret *)
      brF_t K0. clear K0.
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA.
      do 14 eexists. split; [reflexivity|].
      split; [unfold fillWA; exact MU|]. split; [exact WM|]. split; [exact MI|].
      subst nb. change (Z.to_nat 0) with 0%nat in *. cbn [fb_last fb_list map].
      split; [vat_close; exact V|].
      split; [destruct junk; [exact QC| cbn in LJ; lia]|].
      split; [exact ST|].
      split; [split; [exact GOT| exact SHV]|].
      split; [| intros H0; lia].
      unfold id in SZVh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
        [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia.
    - brF_f K0. clear K0.
      assert (NPp : 0 < nb) by lia.
      destruct (QF NPp) as (Q0 & QAM & QIM & SZQ). destruct (FQF NPp) as (FQ & FQS).
      assert (QB47 : 0 <= qA /\ qA + nb <= 2 ^ 47) by (unfold amem_rng, SHB in QAM; lia).
      assert (SZQh : id (shz psegs m qA nb)) by exact SZQ.
      (* +0x0c and a3,a0,7 ; +0x10 bnez -> unimp: UBSan check 1, V is 8-aligned *)
      zstep. zstep. rewrite (land7_mod8 vA) by lia. brF_f K1. clear K1.
      (* +0x14 li a4,0 ; +0x18 auipc ; +0x1c ld the GOT cell ; +0x20 add a0,168 ; +0x24 ld the shadow base ;
         +0x28 not a6,a1 *)
      zstep. zstep. zstep. zstep. zstep. zstep. rewrite (lxor_ones64 qA) by lia.
      (* +0x2c lui ; +0x30 srl a7,a0,3 ; +0x34 add a7,a7,a5 ; +0x38 add t0 ; +0x3c mv a3,a1 *)
      zstep. zstep. zstep. zstep. zstep.
      shr3_lit vA 168.
      replace (Z.shiftr vA 3 + 21 + SHB) with (Z.shiftr vA 3 + SHB + 21) by lia.
      replace (Z_to_bv 64 qA) with (Z_to_bv 64 (qA + 0)) by (f_equal; lia).
      replace (Z_to_bv 64 nb) with (Z_to_bv 64 (nb - 0)) by (f_equal; lia).
      (* the loop, from the memory after the frame's store *)
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
        eapply (fill_loopA (Z.to_nat nb) _ RNG (sp + -16) lo vA qA nb 0 [] junk v mx);
          [ exact AL | exact VIM | exact RV | vat_close; exact V | exact WF | exact MI
          | cbn [app]; apply (u8arr_of_rw_cells _ _ _ _ _ QC) | exact Q0 | exact QAM | exact QIM | exact SEPQ
          | lia | lia | reflexivity | cbn [app]; lia
          | exact ST
          | unfold id in SZVh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
              [| | | exact BANDW| exact SZVh| unfold fillWA; exact MU]; unfold VSIZE; lia
          | unfold id in SZQh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
              [| | | exact BANDW| exact SZQh| unfold fillWA; exact MU]; lia
          | exact FV | exact FVS | exact FQ | exact FQS | ] end.
      intros m' y6 y7 y11 y13 y14 y28 V' BS' MU' WM' MI' ST'.
      unfold A_FILL_X.
      (* the frame and the shadow base's two cells at the loop's last memory: the loop's writes miss them *)
      lazymatch type of FR with rw_cells ?sg _ ?a ?cs =>
        assert (FR' : rw_cells sg m' a cs)
          by (eapply rw_cells_transport; [exact FR| exact MU'| exact WM'|
                cbn [disjoint_from cells_size csize Nat.add length]; repeat split; try exact I; lia]) end.
      clear FR. rename FR' into FR.
      assert (GOT' : rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2
                       [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)])
        by (eapply rw_cells_transport; [exact GOT| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      assert (SHV' : rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address
                       [C8 (Z_to_bv 64 SHB)])
        by (eapply rw_cells_transport; [exact SHV| exact MU'| exact WM'|
              cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia]).
      clear ST. rename ST' into ST.
      (* +0xb0 ld ra ; +0xb4 add sp,16 ; +0xb8 ret *)
      zstep. release_frame FR ST sp. zstep. zstep.
      apply evtF_done. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_fillF.dsl_fill_postA.
      assert (MUT : munch (fillWA sp vA qA nb) m m').
      { unfold fillWA. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU'].
        unfold sub_fp. intros xx Hxx. cbn [outside] in *. clear - Hxx. intuition lia. }
      do 14 eexists. split; [reflexivity|].
      split; [exact MUT|]. split; [exact (wmono_trans psegs _ _ _ WM WM')|]. split; [exact MI'|].
      split; [exact V'|].
      split; [cbn [app] in BS'; exact BS'|].
      split; [exact ST|].
      split; [split; [exact GOT'| exact SHV']|].
      split.
      + unfold id in SZVh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz0_munch;
          [| | | exact BANDW| exact SZVh| exact MUT]; unfold VSIZE; lia.
      + intros _. unfold id in SZQh. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_u32.shz_munch;
          [| | | exact BANDW| exact SZQh| exact MUT]; lia.
  Qed.
End FillA.
