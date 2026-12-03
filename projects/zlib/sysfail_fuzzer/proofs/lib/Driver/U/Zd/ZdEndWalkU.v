(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU ZiEndWalkU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookUProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdEndRawU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition de_carry (m : mem) (pv S opq PB HD PR WN FRA : Z) (FRc : list cell) : Prop :=
  rw_cells psegsUS m (pv + 56) (zs4_cells S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq)
  /\ rw_cells psegsUS m (S + 16) [C8 (Z_to_bv 64 PB)] /\ rw_cells psegsUS m (S + 96) [C8 (Z_to_bv 64 WN)]
  /\ rw_cells psegsUS m (S + 112) [C8 (Z_to_bv 64 PR)] /\ rw_cells psegsUS m (S + 120) [C8 (Z_to_bv 64 HD)]
  /\ rw_cells psegsUS m FRA FRc.

 
Lemma de_carry_pres : forall (m m' : mem) LK SP pv S opq PB HD PR WN FRA FRc,
  de_carry m pv S opq PB HD PR WN FRA FRc -> rpres LK SP (fun _ => False) m m' ->
  rclient_range LK SP (pv + 56) 32 -> rclient_range LK SP S 128 ->
  rclient_range LK SP FRA (Z.of_nat (cells_size FRc)) ->
  de_carry m' pv S opq PB HD PR WN FRA FRc.
Proof.
  intros m m' LK SP pv S opq PB HD PR WN FRA FRc (ZS & C16 & C96 & C112 & C120 & FR) RP RZ RS RF.
  assert (SUB : forall off, 0 <= off -> off + 8 <= 128 -> rclient_range LK SP (S + off) 8).
  { intros off O1 O2. destruct RS as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
    - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - exists b. split; [exact Hb| lia]. }
  unfold de_carry. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - eapply rpres_rw_cells; [exact RP| exact ZS| exact RZ| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C16| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C96| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C112| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact C120| apply SUB; lia| intros a _ []].
  - eapply rpres_rw_cells; [exact RP| exact FR| exact RF| intros a _ []].
Qed.

Lemma de_zs4_split : forall (m : mem) pv state za zf opq,
  rw_cells psegsUS m (pv + 56) (zs4_cells state za zf opq) ->
  rw_cells psegsUS m (pv + 56) [C8 (Z_to_bv 64 state)] /\ rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegsUS m (pv + 72) [C8 (Z_to_bv 64 zf)] /\ rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 opq)].
Proof.
  intros m pv state za zf opq H. unfold zs4_cells in H. rewrite !rw_cells_cons2 in H. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in H.
  replace (pv + 56 + 8) with (pv + 64) in H by lia. replace (pv + 64 + 8) with (pv + 72) in H by lia.
  replace (pv + 72 + 8) with (pv + 80) in H by lia. exact H.
Qed.

Lemma land_ff_mod : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

 
Lemma de_rc : forall stv, -2^31 <= stv < 2^31 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.land (stv + -113) 18446744073709551615) + -1) 18446744073709551615)
                     18446744073709551613)
  = Z_to_bv 64 (if stv =? 113 then -3 else 0).
Proof.
  intros stv R. rewrite !land_ff_mod.
  destruct (Z.eqb_spec stv 113) as [->|NE].
  - apply Z_to_bv_eqm. vm_compute. reflexivity.
  - assert (P : 0 < (stv + -113) mod 2^64) by (Z.div_mod_to_equations; lia).
    rewrite (proj2 (Z.ltb_lt 0 _) P). cbn [Z.b2z].
    apply Z_to_bv_eqm. vm_compute. reflexivity.
Qed.

 
Definition oZF (ob : option N) : list zev := match ob with Some b => [ZF b] | None => [] end.
Definition de_d (d : DS) (ob : option N) : DS := match ob with Some b => sd_blocks d (blk_remove b (d_blocks d)) | None => d end.
Definition de_lb (LB : list block) (ob : option N) (p : bptr) : list block := match ob with Some _ => lb_remove p LB | None => LB end.

 
Definition de_slot (d : DS) (LB : list block) (ob : option N) (p : bptr) (A n P : Z) : Prop :=
  match ob with
  | None => P = 0
  | Some b => blk_lookup b (d_blocks d) = Some (p, n) /\ In (p, A, n) LB /\ P = A + HOOK_HDR
  end.

 
Ltac land_nz K := try rewrite land_ff_mod in K; try (rewrite Z.mod_small in K by lia); lia.

Section DE.
  Context {rc : runConstT}.
  Hypothesis ZFR : zfree_hook_raw.

   
  Lemma de_pend : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    de_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    de_slot d LB ob p A n PB ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       de_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1' (Z_to_bv 64 S) a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xac))) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (replayD raw_malloc raw_free (oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 (Z_to_bv 64 S) (Z_to_bv 64 AddrUS.f_fa_zfree_hook) a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x84))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    destruct ob as [b|]; cbn [de_slot oZF app de_d de_lb] in *.
    -  
      destruct SLOT as (LK0 & INB & EP).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. unfold HOOK_HDR in *.
      cbn [replayD]. apply implM_getD'. rewrite LK0. cbn beta iota.
      apply implMD_bind_cps.
      apply implM_prefix'.
       
      zstep. zstep. zstep. br_f_by B0 ltac:(land_nz B0). try clear B0. zstep. zstep.
      subst PB.
      apply evt_done.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
          [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB| exact TP]. }
      cbv beta. intros [] st2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x98)))) with (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x98)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (CAR2 : de_carry m2 pv S opq (A + 32) HD PR WN (bv_unsigned sp) FRc).
      { eapply de_carry_pres; [exact CAR| | exact RZ| exact RS| left; lia].
        eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []]. }
      clear ZST ZZA ZZF ZOP C16 C96 C112 C120 FR0.
      pose proof CAR2 as (ZS2 & _ & _ & _ & _ & _).
      pose proof (de_zs4_split _ _ _ _ _ _ ZS2) as (ZST2 & _ & _ & _).
      apply evt_done. apply implM_modify_seq. apply implM_prefix'.
       
      zstep. zstep. zstep. br_f B1. try clear B1.
      zstep. zstep. br_f_by B2 ltac:(apply B2; apply land7_mod8; lia). try clear B2.
      apply evt_done. eapply K; eassumption.
    -  
      subst PB.
      apply implM_prefix'.
       
      zstep. zstep. zstep. br_t B0. try clear B0.
      zstep. br_f B1. try clear B1.
      zstep. zstep. br_f_by B2 ltac:(apply B2; apply land7_mod8; lia). try clear B2.
      apply evt_done. eapply K; try eassumption; [reflexivity| apply rpres_refl].
  Qed.

  

  Ltac de_mid_some HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv retoff P :=
    let B0 := fresh "B0" in let B1 := fresh "B1" in let B2 := fresh "B2" in
    zstep; zstep; br_f_by B0 ltac:(land_nz B0); try clear B0; zstep; zstep; zstep;
    subst P;
    apply evt_done;
    eapply implMD_liftP;
    [ eapply ZFR with (st := _) (LB := _) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB| exact TP]
    | ];
    cbv beta;
    let st2 := fresh "st2" in let ms2 := fresh "ms2" in let m2 := fresh "m2" in
    let E2 := fresh "E2" in let HP2 := fresh "HP2" in let SO2 := fresh "SO2" in let MI2 := fresh "MI2" in
    let ST2 := fresh "ST2" in let ERR2 := fresh "ERR2" in let AUX2 := fresh "AUX2" in let RP2 := fresh "RP2" in
    intros [] st2 ms2 (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & m2 & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2);
    subst ms2;
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + retoff)))) with (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + retoff)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]);
    let CAR2 := fresh "CAR2" in
    lazymatch type of CAR with de_carry _ ?pv ?S ?opq ?PB ?HD ?PR ?WN ?FRA ?FRc =>
      assert (CAR2 : de_carry m2 pv S opq PB HD PR WN FRA FRc)
        by (eapply de_carry_pres; [exact CAR| | exact RZ| exact RS| left; lia];
            eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []])
    end;
    let ZS2 := fresh "ZS2" in let ZST2 := fresh "ZST2" in
    pose proof CAR2 as (ZS2 & _ & _ & _ & _ & _);
    pose proof (de_zs4_split _ _ _ _ _ _ ZS2) as (ZST2 & _ & _ & _);
    apply evt_done; apply implM_modify_seq; apply implM_prefix';
    zstep; zstep; zstep; br_f B1; try clear B1;
    zstep; zstep; br_f_by B2 ltac:(apply B2; apply land7_mod8; lia); try clear B2;
    apply evt_done; eapply K; eassumption.

   
  Lemma de_head : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    de_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    de_slot d LB ob p A n HD ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       de_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1' (Z_to_bv 64 S) a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xd4))) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (replayD raw_malloc raw_free (oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1 (Z_to_bv 64 S) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xac))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    destruct ob as [b|]; cbn [de_slot oZF app de_d de_lb] in *.
    - destruct SLOT as (LK0 & INB & EP).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. unfold HOOK_HDR in *.
      cbn [replayD]. apply implM_getD'. rewrite LK0. cbn beta iota.
      apply implMD_bind_cps. apply implM_prefix'.
       
      de_mid_some HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv 0xc0 HD.
    - subst HD. apply implM_prefix'.
       
      zstep. zstep. br_t B0. try clear B0.
      zstep. br_f B1. try clear B1.
      zstep. zstep. br_f_by B2 ltac:(apply B2; apply land7_mod8; lia). try clear B2.
      apply evt_done. eapply K; try eassumption; [reflexivity| apply rpres_refl].
  Qed.

   
  Lemma de_prev : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    de_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    de_slot d LB ob p A n PR ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       de_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1' (Z_to_bv 64 S) a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xfc))) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (replayD raw_malloc raw_free (oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1 (Z_to_bv 64 S) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xd4))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    destruct ob as [b|]; cbn [de_slot oZF app de_d de_lb] in *.
    - destruct SLOT as (LK0 & INB & EP).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. unfold HOOK_HDR in *.
      cbn [replayD]. apply implM_getD'. rewrite LK0. cbn beta iota.
      apply implMD_bind_cps. apply implM_prefix'.
      de_mid_some HP INB ERR AUX MI ST ATL LOSP SPAB AB TP CAR RZ RS KEEP K p A n lo ab errv 0xe8 PR.
    - subst PR. apply implM_prefix'.
      zstep. zstep. br_t B0. try clear B0.
      zstep. br_f B1. try clear B1.
      zstep. zstep. br_f_by B2 ltac:(apply B2; apply land7_mod8; lia). try clear B2.
      apply evt_done. eapply K; try eassumption; [reflexivity| apply rpres_refl].
  Qed.

   
  Lemma de_win : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo ab pv S opq PB HD PR WN : Z) (errv : word) (FRc : list cell) (ob : option N) (p : bptr) (A n : Z),
    RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
    tp = Z_to_bv 64 RATP ->
    de_carry m pv S opq PB HD PR WN (bv_unsigned sp) FRc -> Z.of_nat (cells_size FRc) = 32 ->
    0 < S -> S mod 8 = 0 -> S + 2^13 <= 2^64 -> 0 < pv -> pv + 2^8 <= 2^64 ->
    (forall b, In b LK -> In b (de_lb LB ob p)) ->
    rclient_range LK (bv_unsigned sp) (pv + 56) 32 -> rclient_range LK (bv_unsigned sp) S 128 ->
    de_slot d LB ob p A n WN ->
    (forall (st' : PState) (m' : mem) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (de_lb LB ob p) m' -> ps_so st' = ps_so st -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       de_carry m' pv S opq PB HD PR WN (bv_unsigned sp) FRc ->
       rpres (de_lb LB ob p) (bv_unsigned sp) (fun _ => False) m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (de_d d ob)) st' Q
         (MS (mkR ra' sp gp tp t0' t1' t2' s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x114))) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (replayD raw_malloc raw_free (oZF ob ++ rest) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1 (Z_to_bv 64 S) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0xfc))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until n. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR FRS S0 S8 SH PV0 PVH KEEP RZ RS SLOT K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof CAR as (ZS & C16 & C96 & C112 & C120 & FR0).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    destruct ob as [b|]; cbn [de_slot oZF app de_d de_lb] in *.
    - destruct SLOT as (LK0 & INB & EP).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP INB) as (RA1 & RA2 & RA3 & RA4 & _).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. unfold HOOK_HDR in *.
      cbn [replayD]. apply implM_getD'. rewrite LK0. cbn beta iota.
      apply implMD_bind_cps. apply implM_prefix'.
       
      zstep. zstep. br_f_by B0 ltac:(land_nz B0). try clear B0. zstep. zstep. zstep.
      subst WN.
      apply evt_done.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB) (p := p) (A := A) (n := n) (lo := lo) (ab := ab) (errv := errv);
          [exact HP| exact INB| exact ERR| exact AUX| exact MI| exact ST| exact ATL| exact LOSP| exact SPAB| exact AB| exact TP]. }
      cbv beta. intros [] st2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x110)))) with (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x110)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (CAR2 : de_carry m2 pv S opq PB HD PR (A + 32) (bv_unsigned sp) FRc).
      { eapply de_carry_pres; [exact CAR| | exact RZ| exact RS| left; lia].
        eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []]. }
      apply evt_done. apply implM_modify_seq. apply implM_prefix'.
       
      zstep.
      apply evt_done. eapply K; eassumption.
    - subst WN. apply implM_prefix'.
       
      zstep. zstep. br_t B0. try clear B0.
      apply evt_done. eapply K; try eassumption; [reflexivity| apply rpres_refl].
  Qed.

   
  Lemma de_state : forall (Q : unit * DS -> PState -> machine_state -> Prop) (rest : list zev)
      (d : DS) (st : PState) (LB LK : list block) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 rao s0o s1o : word)
      (lo ab pv S opq PB HD PR WN stv : Z) (errv : word) (j : list byte) (bS : N) (pS : bptr) (AS nS : Z),
    RHEAP st LB m -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp + -32) -> ATOP <= lo -> lo + HOOK_STACK_U + 32 <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    de_carry m pv S opq PB HD PR WN (bv_unsigned sp + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
    blk_lookup bS (d_blocks d) = Some (pS, nS) -> In (pS, AS, nS) LB -> S = AS + HOOK_HDR ->
    0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
    (forall b, In b LK -> In b (lb_remove pS LB)) -> rclient_range LK (bv_unsigned sp + -32) (pv + 56) 32 ->
    (pv + 64 <= RERRNO \/ RERRNO + 4 <= pv + 56) -> (pv + 64 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= pv + 56) ->
    (pv + 64 <= bv_unsigned sp + -32 \/ bv_unsigned sp <= pv + 56) -> pv + 64 <= ab ->
    -2^31 <= stv < 2^31 ->
    (forall (st' : PState) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       RHEAP st' (lb_remove pS LB) m' -> ps_so st' = ps_so st -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       rw_cells psegsUS m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
       rw_cells psegsUS m' (pv + 56) (zs4_cells 0 AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq) ->
       rpres (lb_remove pS LB) (bv_unsigned sp + -32) (fun a => pv + 56 <= a < pv + 64) m m' ->
       implM psegsUS (replayD raw_malloc raw_free rest (sd_blocks d (blk_remove bS (d_blocks d)))) st' Q
         (MS (mkR rao sp gp tp t0' t1' t2' s0o s1o (Z_to_bv 64 (if stv =? 113 then -3 else 0)) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc rao) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (replayD raw_malloc raw_free (ZF bS :: rest) d) st Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 stv) (Z_to_bv 64 pv) (Z_to_bv 64 pv) a1 a2 a3
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x114))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until nS. intros HP ERR AUX MI ST ATL LOSP SPAB AB TP CAR LKS INS ES PV0 PVH PV8 KEEP RZ DE DA PVF PVA STR K.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (proj1 ST) as LO0. unfold HOOK_STACK_U in LOSP.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
    pose proof CAR as (ZS & _ & _ & _ & _ & FR0).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS) as (ZST & ZZA & ZZF & ZOP).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pS, AS, nS) HP INS) as (RA1 & RA2 & RA3 & RA4 & _).
    cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4. unfold HOOK_HDR in *. subst S.
    cbn [replayD]. apply implM_getD'. rewrite LKS. cbn beta iota.
    apply implMD_bind_cps. apply implM_prefix'.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    eapply implMD_liftP.
    { eapply ZFR with (st := st) (LB := LB) (p := pS) (A := AS) (n := nS) (lo := lo) (ab := ab) (errv := errv);
        [exact HP| exact INS| exact ERR| exact AUX| exact MI| rewrite USP; exact ST| exact ATL| rewrite USP; unfold HOOK_STACK_U; lia
        | rewrite USP; lia| exact AB| exact TP]. }
    cbv beta. intros [] st2 ms2
      (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
       & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
    subst ms2. rewrite USP in RP2, ST2.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x12c)))) with (Z_to_bv 64 (addr! (AddrUS.f_deflateEnd + 0x12c)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).
    assert (RP2' : rpres LK (bv_unsigned sp + -32) (fun _ => False) m m2)
      by (eapply rpres_weaken; [exact RP2| lia| exact KEEP| intros a []]).
    assert (ZS2 : rw_cells psegsUS m2 (pv + 56) (zs4_cells (AS + 32) AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq))
      by (eapply rpres_rw_cells; [exact RP2'| exact ZS| exact RZ| intros a _ []]).
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao])
      by (eapply rpres_rw_cells; [exact RP2'| exact FR0| left; lia| intros a _ []]).
    pose proof (de_zs4_split _ _ _ _ _ _ ZS2) as (ZST2 & ZZA2 & ZZF2 & ZOP2).
    clear ZS ZST ZZA ZZF ZOP FR0 CAR.
    apply evt_done. apply implM_modify_seq.
    assert (ERR2h : hide (rw_cells psegsUS m2 RERRNO [C4 errv])) by exact ERR2.
    assert (AUX2h : hide (rauxv_ok m2 ab)) by exact AUX2.
    clear ERR2 AUX2.
    pose proof (munch_refl [(pv + 56, pv + 64)] m2) as MU3.
    pose proof (wmono_refl psegsUS m2) as WM3.
    apply implM_prefix'.
     
    zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep. zstep.
    apply evt_done.
    rewrite (de_rc stv STR).
    match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegsUS)] => set (m4 := mm) in * end.
    assert (RZ8 : rclient_range (lb_remove pS LB) (bv_unsigned sp + -32) (pv + 56) 8).
    { destruct RZ as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left| right; right].
      - unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
      - exists b. split; [apply KEEP; exact Hb| lia]. }
    assert (WOK : rclient_write_ok (lb_remove pS LB) (pv + 56, pv + 64)).
    { replace (pv + 64) with (pv + 56 + 8) by lia. eapply rclient_range_wok; [| lia| exact RZ8]. lia. }
    unfold hide in ERR2h, AUX2h.
    eapply K.
    - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3| constructor; [exact WOK| constructor]].
    - exact SO2.
    - assumption.
    - assumption.
    - eapply rw_cells_transport; [exact ERR2h| exact MU3| exact WM3| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia].
    - eapply rauxv_ok_frame; [exact AUX2h| exact MU3| exact WM3| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]].
    - unfold zs4_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
      replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
      replace (pv + 72 + 8) with (pv + 80) by lia.
      split; [assumption|]. split; [assumption|]. split; assumption.
    - eapply rpres_trans.
      + eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a []].
      + eapply rpres_of_munch'; [exact MU3| exact WM3|].
        intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; exact Hd| exact I].
  Qed.
End DE.
