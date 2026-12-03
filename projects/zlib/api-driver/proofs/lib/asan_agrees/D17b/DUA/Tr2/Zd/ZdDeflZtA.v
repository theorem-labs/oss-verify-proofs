(* reloc14 d3d0ecfe9d9bf361aba0ffad39bf41c9 *)
(*              (ASan deflate at flush > Z_BLOCK,           ;       's arm-10 gap 1,                      ): deflate()'s
   entry on the set-17 dsl ASan image (partd/dis/a_deflate.s is set 16; the offsets are the same) in the footprint form,
   ZdParamsA1.apa_headA's recipe: [adz_badflushA] the 352-byte frame, deflateStateCheck inline (the status by the
   57 .. 113 bitmask or 42 / 666), then `flush > Z_BLOCK` (unsigned, so a negative flush too): the epilogue (+ 0x29f0)
   with a0 = Z_STREAM_ERROR, nothing written but the frame. deflate_run6agF's DKH caps flush at 5, so deflate_hkGA r2's
   flush 6 case runs here. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdPrimeA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.

(** ZdParamsA1.ltu_cA, word for word (r1, W4b(d): zd/pa is not laid, so this file does not read it) *)
Lemma ltu_cZ : forall c x, 0 <= c < 2 ^ 31 -> -2 ^ 63 <= x < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 c) (Z_to_bv 64 x) = true <-> (x < 0 \/ c < x).
Proof.
  intros c x Hc H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  rewrite (Z.mod_small c) by lia. Z.div_mod_to_equations. lia.
Qed.

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S apart from it *)
Definition adzA_geo (sp lo pv S : Z) : Prop :=
  lo + 352 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 352
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrA.img_hi <= S /\ AddrA.img_hi <= pv /\ AddrA.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state with their shadow *)
Definition adzA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (sp - 352) 352 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

Section Walk.
Context {rc : runConstT}.

(* + 0x11c: li a3,5 ; bgeu a3,a1 (not taken: flush > 5 unsigned) ; j + 0x29f0 ; the 13 restores ; add sp ; ret *)
Local Ltac ztail FR ST sp KX RT flush FLR FLB :=
  zstep; zstep;
  rewrite (proj2 (ltu_cZ 5 flush ltac:(lia) FLR) FLB); cbn [negb];
  zstep; do 14 zstep; release_frame FR ST sp; zstep; apply evtF_done;
  try (match goal with |- context [Z_to_bv 64 (?a + 352)] => replace (a + 352) with sp by lia end);
  eapply KX; try eassumption; eapply A_dkitF.rt_cellsA_hi; [exact RT | eassumption | eassumption | lia].

(** deflate(strm = pv, flush) with flush outside 0 .. Z_BLOCK: Z_STREAM_ERROR, only the frame written *)
Lemma adz_badflushA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (za zf st flush : Z)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  adzA_geo sp lo pv S -> adzA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
  rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf)] ->
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st)] ->
  shz0 psegs m pv 112 -> shz0 psegs m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> drk_status_ok st -> -2 ^ 63 <= flush < 2 ^ 63 -> (flush < 0 \/ 5 < flush) ->
  (forall (m' : mem) (y13 y14 y15 : word),
     munch [(sp - 352, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rt_cellsA m' -> stk psegs m' lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 flush) (Z_to_bv 64 pv) y13 y14
               y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 flush) x12
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrA.f_deflate) fc None m (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m za zf st flush x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC SZP SZS ZA ZF SOK FLR FLB KX.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 352, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* addi sp,-352 ; the 13 saves ; mv a2,a0 ; li a0,-2 ; bnez a2 (taken) *)
  zstep. carve_frame 352%nat ST. unhide PVA. unhide SA.
  (* the 13 saves, one sentence each (     per-sentence gate; was do 13 zstep, 15.8 s u in one sentence) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVA. hide SA.
  zstep. zstep. zstep. brF_t K0. clear K0.
  (* auipc ; ld GOT ; ld s5 = SHB ; add a3,a2,64 ; srl ; add ; lbu shadow(pv + 64) ; beqz ; ld zalloc ; bnez *)
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_true. zstep. zstep. brF_t K1. clear K1.
  (* add a3,a2,72 ; srl ; add ; lbu shadow(pv + 72) ; beqz ; ld zfree ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_true. zstep. zstep. brF_t K2. clear K2.
  (* add s7,a2,56 ; srl s0 ; add s0 ; lbu shadow(pv + 56) ; beqz ; ld state ; bnez *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_true. zstep. zstep. brF_t K3. clear K3.
  (* srl a4,a3,3 ; add ; lbu shadow(S) ; beqz ; ld state->strm ; beq a4,a2 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_true. zstep. zstep. brF_t K4. clear K4.
  (* add a3,a3,8 ; srl ; add ; lb shadow(S + 8) ; beqz ; lw status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_true. zstep. rewrite (sx32_small st) by lia.
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - (* 42: add ; li ; bltu taken ; li 666 ; beq not taken ; li 42 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_f K6. clear K6. zstep. zstep. brF_t K7. clear K7.
    ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - zstep. zstep. zstep. brF_f K5. clear K5. zstep. zstep. zstep. zstep. zstep. brF_f K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
  - (* 666: bltu taken ; li 666 ; beq taken *)
    zstep. zstep. zstep. brF_t K5. clear K5. zstep. zstep. brF_t K6. clear K6. ztail FR ST sp KX RT flush FLR FLB.
Qed.

End Walk.
