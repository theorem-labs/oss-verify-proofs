(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A34_forget.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require CloseSelection.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Definition entry : Z := 0x905d0.
Definition loop : Z := 0x905e0.
Definition next : Z := 0x90618.
Definition hit : Z := 0x90bb8.
Definition done : Z := 0x90bd4.
Section Scan.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (Q : machine_state -> Prop) (m : word -> option byte)
    (FR : bvmap 5 word) (fc : bv 32) (V pv : Z) (v : vmc).
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s5 s7 s8 s9 s10 t3 t4 t5 t6 : word).
  Let state pc a0 a1 a2 a3 a4 a5 a6 a7 :=
    evtF psegsAS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 (wz V) s5 (wz pv) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
                  FR (wz pc) fc None m (seg_rom psegsAS)).

  Let row pc i a2 a5 a6 a7 := state pc (wz (V+24*i+200)) (wz(V+24*i+192)) a2 (wz (16-i)) (wz 5) a5 a6 a7.
  Let found i a7 := row hit i (wz pv) (wz (shadow_of V+(24+3*i))) (wz 0) a7.
  Lemma iter i k p n a2 a5 a6 a7 :
    0<=i<16 -> 0<=V -> V+648<=2^47 -> V mod 8=0 -> 0<=k<2^31 -> 0<=p<2^64 -> 0<=pv<2^64 ->
    rw_cells psegsAS m (V+24*i+192) (hcell(k,p,n)) ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    (k=5 -> p=pv -> found i a7) ->
    ((k<>5 \/ p<>pv) -> forall b2 b5 b6,row next i b2 b5 b6 a7) ->
    row loop i a2 a5 a6 a7.
  Proof.
    intros IR VL VU AL KR PR PVR VE SZ FV FS HIT MISS.
    unfold row,state,loop in *. unfold shz0 in SZ.
    rewrite (forget34_shadow_len V AL) in SZ, FS. unfold VSIZE in FV.
    assert (ESK : Z.shiftr (V + 24*i + 192) 3 + SHB = shadow_of V + (24+3*i))
      by exact (forget34_shadow_at V i 24 AL VL ltac:(lia) ltac:(lia)).
    assert (ESP : Z.shiftr (V + 24*i + 200) 3 + SHB = shadow_of V + (25+3*i))
      by exact (forget34_shadow_at V i 25 AL VL ltac:(lia) ltac:(lia)).
    assert (SR : 0 <= shadow_of V /\ shadow_of V + 81 <= 2^64)
      by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2^3) with 8; Z.div_mod_to_equations; lia).
    change (Z.of_nat 81) with 81 in FS. unfold hcell in VE.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsAS m (V + 24*i + 192)
       [C4 (wz k); C4 (wz 0)] [C8 (wz p); C8 (wz n)]) VE) as [_ PE].
    cbn [cells_size csize Nat.add] in PE.
    replace (V + 24*i + 192 + Z.of_nat 8) with (V + 24*i + 200) in PE by lia.

    do 2 zstep. rewrite ESK. shz_rd SZ (24+3*i). zstep. zstep. if_false.
    replace (V+24*i+200+-8) with (V+24*i+192) by ring.
    zstep. rewrite (sx32_small k) by lia. zstep.
    destruct (Z.eq_dec k 5) as [EK|NK].
    - brF_f G. clear G. do 3 zstep. replace (V+24*i+192+8) with (V+24*i+200) by ring.
      rewrite ESP. shz_rd SZ (25+3*i). zstep. zstep. if_true. zstep. zstep.
      destruct (Z.eq_dec p pv) as [EP|NP].
      + brF_t G. subst p. exact (HIT EK eq_refl).
      + brF_f G. apply MISS. now right.
    - brF_t G. apply MISS. now left.
  Qed.

  Lemma advance i a2 a5 a6 a7 : 0<=i<15 ->
    row loop (i+1) a2 a5 a6 a7 -> row next i a2 a5 a6 a7.
  Proof.
    intros bound K. unfold row,state,next in *. do 4 zstep. brF_t H;clear H.
    replace (V+24*i+216) with (V+24*(i+1)+192) by ring.
    replace (V+24*i+224) with (V+24*(i+1)+200) by ring.
    replace (16-i+-1) with (16-(i+1)) by ring. exact K.
  Qed.
  Lemma scan (target:N) tag fuel j a2 a5 a6 a7 :
    VAT psegsAS m V v -> vmc_wf v -> amem_rng V VSIZE -> V mod 8=0 -> 0<=pv<2^64 ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    CloseSelection.selected v target tag pv -> (target<16)%N -> 0<=j -> j+Z.of_nat fuel=Z.of_N target ->
    found (Z.of_N target) a7 -> row loop j a2 a5 a6 a7.
  Proof.
    revert j a2 a5 a6. induction fuel as [|fuel IH];intros j a2 a5 a6 VT WF VR AL PVR SZ FV FS SEL TI J0 LAST END.
    all: assert (IR:0<=j<16) by lia;pose proof (wf_h_len v WF) as HL.
    all: destruct (nth_error (mv_h v) (Z.to_nat j)) as [[[k p] n]|] eqn:NTH;
        [|apply nth_error_None in NTH;unfold NHANDLES in HL;lia].
    all: pose proof (proj1 (Forall_forall _ _) (wf_h v WF) _ (nth_error_In _ _ NTH)) as HR;
      cbn in HR;unfold zi31,zu64 in HR;destruct HR as (KR & PR & NR).
    all: destruct (proj1 (VAT_hsplit psegsAS m V v HL) VT) as (_ & HH & _);
       destruct (nth_error_split _ _ _ NTH) as (pre & post & SPL & LEN);rewrite SPL in HH;
       destruct (proj1 (hcells_split3 psegsAS m (V+192) pre (k,p,n) post) HH) as (_ & VE & _);
       rewrite LEN,Z2Nat.id in VE by lia;replace (V+192+24*j) with (V+24*j+192) in VE by ring.
    all: eapply (iter j k p n);try eassumption;try solve [unfold amem_rng,VSIZE,SHB,HIGHMEM_LO in VR;lia].
    - intros. replace j with (Z.of_N target) by lia. exact END.
    - intros NE. destruct SEL as [E _]. replace (Z.to_nat j) with (N.to_nat target) in NTH by lia.
      rewrite E in NTH. injection NTH as K P T. unfold DslZlibS.K_GZ in K. exfalso;destruct NE;congruence.
    - intros -> ->. destruct SEL as [_ U]. pose proof (U (Z.to_nat j) n ltac:(lia) NTH). lia.
    - intros NE b2 b5 b6. apply advance;[lia|]. apply IH;try assumption;lia.
  Qed.
  Lemma start (target:N) tag a0 a1 a2 a3 a4 a5 a6 a7 :
    VAT psegsAS m V v -> vmc_wf v -> amem_rng V VSIZE -> V mod 8=0 -> 0<=pv<2^64 ->
    shz0 psegsAS m V VSIZE -> rng RNG V VSIZE -> rng RNG (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
    CloseSelection.selected v target tag pv -> (target<16)%N ->
    found (Z.of_N target) a7 -> state entry a0 a1 a2 a3 a4 a5 a6 a7.
  Proof.
    intros VT WF VR AL PVR SZ FV FS SEL TI K.
    unfold state,entry. do 4 zstep.
    replace (V+192) with (V+24*0+192) by ring. replace (V+200) with (V+24*0+200) by ring.
    exact (scan target tag (N.to_nat target) 0 a2 a5 a6 a7 VT WF VR AL PVR SZ FV FS SEL TI ltac:(lia) ltac:(lia) K).
  Qed.
End Scan.
