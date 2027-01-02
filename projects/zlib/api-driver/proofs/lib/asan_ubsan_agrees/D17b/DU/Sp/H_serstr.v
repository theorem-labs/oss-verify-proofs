(*         (Part D,           ): dsl_ser_str(S, p) on the UBSan image (dsl.c; table form), compositional over the S cells:
   [s] -> [s ++ ser_str (NULL or the C string at p)]: NULL is ser_u32(0xFFFFFFFF); a string is ser_u32(min(strlen, 0xFFFFFFFE))
   then its bytes (F_strlen.strlen_spec, H_seru32, H_serbytes). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Pf Require Import F_strlen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_fold. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_serbytes. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_seru32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_DSL_SER_STR : Z := AddrU.f_dsl_ser_str.

(** ser_u32 sees its value modulo 2^32 (clang's sext.w of the length) *)
Lemma byte_mod32 : forall a j, 0 <= j -> j + 8 <= 32 -> (a / 2^j) mod 2^8 = ((a mod 2^32) / 2^j) mod 2^8.
Proof.
  intros a j Hj Hj8. apply Z.bits_inj'. intros n Hn. destruct (Z_lt_dec n 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma ser_u32_mod : forall a b, a mod 2^32 = b mod 2^32 -> DslState.ser_u32 a = DslState.ser_u32 b.
Proof.
  intros a b H. unfold DslState.ser_u32. cbn [le_bytes]. rewrite !Z.div_div by lia.
  f_equal; [| f_equal; [| f_equal; [| f_equal]]].
  - rewrite (Znumtheory.Zmod_div_mod 256 (2^32) a), (Znumtheory.Zmod_div_mod 256 (2^32) b), H by (try lia; exists 16777216; reflexivity).
    reflexivity.
  - change (a / 256 mod 256) with (a / 2^8 mod 2^8). change (b / 256 mod 256) with (b / 2^8 mod 2^8).
    rewrite (byte_mod32 a 8), (byte_mod32 b 8), H by lia. reflexivity.
  - change (a / (256 * 256) mod 256) with (a / 2^16 mod 2^8). change (b / (256 * 256) mod 256) with (b / 2^16 mod 2^8).
    rewrite (byte_mod32 a 16), (byte_mod32 b 16), H by lia. reflexivity.
  - change (a / (256 * 256 * 256) mod 256) with (a / 2^24 mod 2^8). change (b / (256 * 256 * 256) mod 256) with (b / 2^24 mod 2^8).
    rewrite (byte_mod32 a 24), (byte_mod32 b 24), H by lia. reflexivity.
Qed.
Lemma ser_u32_swrap : forall x, DslState.ser_u32 (bv_swrap 32 x) = DslState.ser_u32 x.
Proof.
  intros x. apply ser_u32_mod. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 `div` 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
(** a C string's serialization, in the shape the walk produces *)
Lemma ser_str_some : forall p (str : list byte) (sv : option (list Z)), sv = (if p =? 0 then None else Some (map bv_unsigned str)) -> p <> 0 ->
  DslState.ser_str sv
  = DslState.ser_u32 (bv_swrap 32 (if 4294967294 <? Z.of_nat (length str) then 4294967294 else Z.of_nat (length str))) ++ map bv_unsigned str.
Proof.
  intros p str sv -> PN. replace (p =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN).
  unfold DslState.ser_str. rewrite DslLemmas.lengthN_length, length_map, nat_N_Z. rewrite ser_u32_swrap. reflexivity.
Qed.

Definition ser_str_post (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (sv : option (list Z)) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(sp - 48, sp); (A, A + 20)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo sp
    /\ scells m' A (s ++ DslState.ser_str sv).

Lemma dsl_ser_str_spec : forall (sp lo A p : Z) (s : list Z) (str slack : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegs m -> stk psegs m lo sp -> lo + 48 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> (A + 20 <= lo \/ sp <= A) -> scells m A s -> 0 <= p < 2^64 ->
  (p <> 0 -> bytes_at psegs m p (str ++ Z_to_bv 8 0 :: slack) /\ ~ In (Z_to_bv 8 0) str
             /\ ((- (p + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))
             /\ p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= lo
             /\ (p + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= A \/ A + 20 <= p)) ->
  evt psegs (ser_str_post x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s
               (if p =? 0 then None else Some (map bv_unsigned str)) m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A) (Z_to_bv 64 p) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_SER_STR) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros MI ST LO AL RA A8 A0 AB AP SC PR STRP.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(sp - 48, sp); (A, A + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold scells in SC. unfold U_DSL_SER_STR.
  (* addi sp,-32 ; sd ra s0 s1 s2 ; mv s0,a0 ; beqz a1 *)
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec p 0) as [P0|PN].
  - (* NULL: li a1,-1 ; mv a0,s0 ; ld ra s0 s1 s2 ; addi sp,32 ; j dsl_ser_u32 *)
    subst p. br_t Br. try clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep. zstep.
    eapply evt_mono; [eapply (dsl_ser_u32_spec sp lo A _ s _ F fc); [exact MI| exact ST| lia| exact AL| exact RA| exact A8| exact A0| exact AB| exact AP| exact SC]|].
    intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m' & E & MU' & WM' & MI' & ST' & SC').
    exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, x28, x29, x30, x31, m'. split; [exact E|].
    split. { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']]. unfold sub_fp. cbn [outside]. intros x (H1 & H2 & _).
             refine (conj _ (conj H2 I)). lia. }
    split; [eapply wmono_trans; [exact WM| exact WM']|]. split; [exact MI'|]. split; [exact ST'|].
    match type of SC' with scells _ _ (_ ++ DslState.ser_u32 ?V) =>
      replace (DslState.ser_u32 V) with (DslState.ser_str (if 0 =? 0 then None else Some (map bv_unsigned str))) in SC' by reflexivity end.
    exact SC'.
  - br_f Br. try clear Br.
    destruct (STRP PN) as (BY & NZ & PAD & PLO & PAPT).
    (* mv s1,a1 ; mv a0,a1 ; jal strlen *)
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      assert (BY1 : bytes_at psegs mx p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY| exact MU|]; rewrite length_app; cbn [length]; cbn; lia) end.
    eapply evt_cut.
    { eapply strlen_spec with (a0 := Z_to_bv 64 p) (str := str) (slack := slack);
        [rewrite unsigned_lit by lia; exact BY1| exact NZ| rewrite unsigned_lit by lia; exact PAD| exact MI]. }
    cbv beta. intros ms' PO. unfold strlen_post in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & BY2).
    rewrite unsigned_lit in BY2 by lia.
    rewrite (ret_pc_even (addr! (AddrU.f_dsl_ser_str + 0x28))) by (cbn; lia).
    match goal with H : rw_cells psegs ?m1 (sp + -32) _ |- _ => rename H into FR1 end.
    match goal with H : stk psegs ?m1 lo (sp + -32) |- _ => rename H into ST1 end.
    assert (FR2 : rw_cells psegs m2 (sp + -32) _) by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| cbn; trivial]).
    assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; trivial]).
    assert (SC2 : rw_cells psegs m2 A _) by (eapply rw_cells_transport; [exact SC| exact MU2| exact WM2| cbn; trivial]).
    clear FR1 ST1 SC.
    (* li a1,1 ; slli ; addi -2 ; mv s2,a0 ; bltu a0,a1 *)
    zstep. zstep. zstep. zstep. zstep.
    set (L := Z.of_nat (length str)) in *.
    destruct (Z_lt_dec L 4294967294) as [LT|GE].
    + br_t Br. try clear Br. zstep. zstep. zstep.
      replace (L + 0) with (if 4294967294 <? L then 4294967294 else L) by (replace (4294967294 <? L) with false by (symmetry; apply Z.ltb_ge; lia); lia).
      set (C := if 4294967294 <? L then 4294967294 else L) in *.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -32) lo A _ s _ F fc);
          [ exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| reflexivity| exact A8| exact A0| exact AB| lia| exact SC2]. }
      intros ms3 PO3. destruct PO3 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
      rewrite (ret_pc_even (addr! (AddrU.f_dsl_ser_str + 0x4c))) by (cbn; lia).
      assert (FR3 : rw_cells psegs m3 (sp + -32) _) by (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3| cbn; lia]).
      assert (BY3 : bytes_at psegs m3 p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY2| exact MU3|]; rewrite length_app; cbn [length]; cbn; lia).
      clear FR2.
      (* mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; ld ra s0 s1 s2 ; addi sp,32 ; j dsl_ser_bytes *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      pose proof (proj1 (bytes_at_app psegs m3 p str _) BY3) as [BYs _].
      eapply evt_mono.
      { eapply (dsl_ser_bytes_spec A p L _ str m3 F fc); [exact A8| exact A0| exact AB| exact BYs| lia| reflexivity| lia| exact MI3| exact SC3]. }
      intros ms4 (w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m4 & E4 & MU4 & WM4 & MI4 & SC4).
      exists w5, w6, w7, w11, w12, w13, w14, w15, w16, w17, t3, t4, t5, t6, m4. split; [exact E4|].
      split.
      { eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]| eapply munch_weaken; [| exact MU3]]
                            | eapply munch_weaken; [| exact MU4]];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia. }
      split; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WM2]| exact WM3]| exact WM4]|].
      split; [exact MI4|].
      split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]|].
      rewrite <- app_assoc in SC4. rewrite (ser_str_some p str _ eq_refl PN). subst C. subst L. exact SC4.
    + br_f Br. try clear Br. zstep. zstep. zstep. zstep.
      replace (Z_to_bv 64 (-2)) with (Z_to_bv 64 (bv_swrap 32 (if 4294967294 <? L then 4294967294 else L)))
        by (f_equal; destruct (Z.ltb_spec 4294967294 L); [reflexivity| replace L with 4294967294 by lia; reflexivity]).
      set (C := if 4294967294 <? L then 4294967294 else L) in *.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -32) lo A _ s _ F fc);
          [ exact MI2| exact ST2| lia| clear - AL; Z.div_mod_to_equations; lia| reflexivity| exact A8| exact A0| exact AB| lia| exact SC2]. }
      intros ms3 PO3. destruct PO3 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m3 & -> & MU3 & WM3 & MI3 & ST3 & SC3).
      rewrite (ret_pc_even (addr! (AddrU.f_dsl_ser_str + 0x4c))) by (cbn; lia).
      assert (FR3 : rw_cells psegs m3 (sp + -32) _) by (eapply rw_cells_transport; [exact FR2| exact MU3| exact WM3| cbn; lia]).
      assert (BY3 : bytes_at psegs m3 p (str ++ Z_to_bv 8 0 :: slack))
        by (eapply bytes_at_transport; [exact BY2| exact MU3|]; rewrite length_app; cbn [length]; cbn; lia).
      clear FR2.
      (* mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; ld ra s0 s1 s2 ; addi sp,32 ; j dsl_ser_bytes *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR3 ST3 sp. zstep. zstep.
      pose proof (proj1 (bytes_at_app psegs m3 p str _) BY3) as [BYs _].
      eapply evt_mono.
      { eapply (dsl_ser_bytes_spec A p L _ str m3 F fc); [exact A8| exact A0| exact AB| exact BYs| lia| reflexivity| lia| exact MI3| exact SC3]. }
      intros ms4 (w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m4 & E4 & MU4 & WM4 & MI4 & SC4).
      exists w5, w6, w7, w11, w12, w13, w14, w15, w16, w17, t3, t4, t5, t6, m4. split; [exact E4|].
      split.
      { eapply munch_trans; [eapply munch_trans; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]| eapply munch_weaken; [| exact MU3]]
                            | eapply munch_weaken; [| exact MU4]];
          unfold sub_fp; cbn [outside]; intros x HX; decompose [and] HX; repeat split; try exact I; lia. }
      split; [eapply wmono_trans; [eapply wmono_trans; [eapply wmono_trans; [exact WM| exact WM2]| exact WM3]| exact WM4]|].
      split; [exact MI4|].
      split; [eapply stk_transport_disjoint; [exact ST3| exact MU4| exact WM4| cbn; lia]|].
      rewrite <- app_assoc in SC4. rewrite (ser_str_some p str _ eq_refl PN). subst C. subst L. exact SC4.
Qed.
