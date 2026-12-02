(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation wz := (Z_to_bv 64).

Definition loop_pc := (addr! (AddrAUS.f_slot_forget+0x2c)).
Definition next_pc := (addr! (AddrAUS.f_slot_forget+0x6c)).
Definition hit_pc := (addr! (AddrAUS.f_slot_forget+0x8c)).
Definition exit_pc := (addr! (AddrAUS.f_slot_forget+0xbc)).
Definition prior (v:vmc) k p i := forall j n, 0<=j<i -> nth_error (mv_h v) (Z.to_nat j)<>Some(k,p,n).
Lemma shadow_len : forall V, V mod 8 = 0 -> nshz V VSIZE = 81%nat.
Proof.
  intros V AL. unfold nshz, VSIZE. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  replace ((V + 648 - 1) / 8 - V / 8 + 1) with 81 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Lemma shadow_at : forall V i k, V mod 8 = 0 -> 0 <= V -> 0 <= i -> 0 <= k ->
  Z.shiftr (V + 24*i + 8*k) 3 + SHB = shadow_of V + (k + 3*i).
Proof.
  intros. unfold shadow_of. replace (V + 24*i + 8*k) with (V + 8*(k + 3*i)) by ring.
  rewrite ShadowA.shr3_add by lia. ring.
Qed.


Section Scan.
 Context {rc:runConstT}.
 Variables (R:footprint) (Q:machine_state->Prop) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32) (V kind pv:Z) (v:vmc).
 Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t5 t6:word).
 Definition row_state pc i t2 a3 a4 a6 t3 t4 :=
   evtF psegsAUS R Q (MS (mkR ra sp gp tp (wz (2^64-1-(V+192))) (wz 384) t2 s0 s1 (wz V) (wz kind) (wz pv)
      a3 a4 (wz SHB) a6 (wz (24*i)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS)).
 Lemma iter i k p n t2 a3 a4 a6 t3 t4 :
   0<=i<16 -> 0<=V -> V+648<=2^47 -> V mod 8=0 -> 0<=kind<2^31 -> 0<=k<2^31 -> 0<=pv<2^64 -> 0<=p<2^64 ->
   rw_cells psegsAUS m (V+24*i+192) (hcell (k,p,n)) ->
   shz0 psegsAUS m V VSIZE -> rng R V VSIZE -> rng R (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
   (k=kind -> p=pv -> row_state hit_pc i (wz (shadow_of V+(24+3*i))) (wz (V+24*i+192)) (wz (V+24*i+200)) (wz (V+24*i)) (wz (shadow_of V+(25+3*i))) (wz p)) ->
   ((k<>kind \/ p<>pv) -> forall t2' a3' a4' a6' t3' t4',row_state next_pc i t2' a3' a4' a6' t3' t4') ->
   row_state loop_pc i t2 a3 a4 a6 t3 t4.
 Proof.
   intros IR VL VT AL KR JR PR JR' VE SZ FV FS HIT MISS.
   unfold row_state,loop_pc in *. unfold shz0 in SZ. rewrite (shadow_len V AL) in SZ, FS. unfold VSIZE in FV.
   assert (ESK:Z.shiftr (V+24*i+192) 3+SHB = shadow_of V+(24+3*i)) by exact (shadow_at V i 24 AL VL ltac:(lia) ltac:(lia)).
   assert (ESP:Z.shiftr (V+24*i+200) 3+SHB = shadow_of V+(25+3*i)) by exact (shadow_at V i 25 AL VL ltac:(lia) ltac:(lia)).
   assert (SR : 0<=shadow_of V /\ shadow_of V+81<=2^64)
      by (unfold shadow_of,SHB;rewrite Z.shiftr_div_pow2 by lia;change (2^3) with 8;Z.div_mod_to_equations;lia).
   change (Z.of_nat 81) with 81 in FS. unfold hcell in VE.
   pose proof (proj1 (Startup_kit.rw_cells_app psegsAUS m (V+24*i+192) [C4 (wz k);C4 (wz 0)] [C8 (wz p);C8 (wz n)]) VE) as (_ & PE).
   cbn [cells_size csize Nat.add] in PE. replace (V+24*i+192+Z.of_nat 8) with (V+24*i+200) in PE by lia.
   zstep. brF_f B. clear B. do 4 zstep. rewrite ESK. shz_rd SZ (24+3*i). zstep. zstep. if_false.
   zstep. rewrite (sx32_small k) by lia. zstep. destruct (Z.eq_dec k kind) as [EK|NK].
   - brF_f B. clear B. do 3 zstep. rewrite ESP. shz_rd SZ (25+3*i). zstep. zstep. if_false. zstep. zstep.
     destruct (Z.eq_dec p pv) as [EP|NP].
     + brF_t B. apply HIT;assumption.
     + brF_f B. apply MISS. right;exact NP.
   - brF_t B. apply MISS. left;exact NK.
 Qed.
 Lemma backedge i t2 a3 a4 a6 t3 t4 : 0<=i<16 ->
   (i=15 -> row_state exit_pc (i+1) t2 a3 a4 a6 t3 t4) ->
   (i<15 -> row_state loop_pc (i+1) t2 a3 a4 a6 t3 t4) ->
   row_state next_pc i t2 a3 a4 a6 t3 t4.
 Proof.
   intros IR END MORE. unfold row_state,next_pc in *. zstep. replace (24*i+24) with (24*(i+1)) by ring. zstep.
   destruct (Z.eq_dec i 15) as [EQ|NE].
   - brF_f B. zstep. apply END;exact EQ.
   - brF_t B. apply MORE;lia.
 Qed.
 Lemma scan (fuel:nat) i t2 a3 a4 a6 t3 t4 :
   (fuel+Z.to_nat i=16)%nat -> (0<fuel)%nat -> 0<=i -> prior v kind pv i ->
   VAT psegsAUS m V v -> vmc_wf v -> amem_rng V VSIZE -> V mod 8=0 -> 0<=kind<2^31 -> 0<=pv<2^64 ->
   shz0 psegsAUS m V VSIZE -> rng R V VSIZE -> rng R (shadow_of V) (Z.of_nat (nshz V VSIZE)) ->
   (prior v kind pv 16 -> forall t2' a3' a4' a6' t3' t4', row_state exit_pc 16 t2' a3' a4' a6' t3' t4') ->
   (forall j n, 0<=j<16 -> prior v kind pv j -> nth_error (mv_h v) (Z.to_nat j)=Some(kind,pv,n) ->
    row_state hit_pc j (wz (shadow_of V+(24+3*j))) (wz (V+24*j+192)) (wz (V+24*j+200)) (wz (V+24*j)) (wz (shadow_of V+(25+3*j))) (wz pv)) ->
   row_state loop_pc i t2 a3 a4 a6 t3 t4.
 Proof.
   revert i t2 a3 a4 a6 t3 t4. induction fuel as [|fuel IH];intros i t2 a3 a4 a6 t3 t4 LEN POS I0 PRE VT WF VR AL KR PR SZ FV FS END HIT;[lia|].
   assert (IR:0<=i<16) by lia. pose proof (wf_h_len v WF) as HL. unfold NHANDLES in HL.
   destruct (nth_error (mv_h v) (Z.to_nat i)) as [[[k p] n]|] eqn:NTH;[|apply nth_error_None in NTH;lia].
   pose proof (wf_h v WF) as WH. rewrite Forall_forall in WH. specialize (WH _ (nth_error_In _ _ NTH)).
   cbn in WH. unfold zi31,zu64 in WH. destruct WH as (K0 & P0 & N0).
   destruct (proj1 (VAT_hsplit psegsAUS m V v HL) VT) as (_ & HH & _).
   destruct (nth_error_split _ _ _ NTH) as (pre & post & SPL & P_LEN). rewrite SPL in HH.
   destruct (proj1 (hcells_split3 psegsAUS m (V+192) pre (k,p,n) post) HH) as (_ & VE & _).
   rewrite P_LEN,Z2Nat.id in VE by lia. replace (V+192+24*i) with (V+24*i+192) in VE by ring.
   eapply (iter i k p n);try eassumption.
   1-2: unfold amem_rng,VSIZE,SHB,HIGHMEM_LO in VR;lia.
   - intros -> ->. eapply HIT;eassumption.
   - intros MISS z2 b3 b4 b6 z3 z4.
     assert (NEXT:prior v kind pv (i+1)).
     { intros j n' J. destruct (Z.eq_dec j i) as [->|NE];[|apply PRE;lia]. rewrite NTH. intros E. injection E as K P N. destruct MISS;congruence. }
     apply backedge;[exact IR| |].
     + intros ->. apply END;exact NEXT.
     + intro LT. eapply (IH (i+1));try eassumption;lia.
 Qed.
End Scan.
