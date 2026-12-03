(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFiledAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderGlobalAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderReadWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderFiledAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderGlobalAU HeaderSpecAU DeflateTuneSuffixAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateDictionarySlotA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Module Q := HeaderSpecAU.
Section Store.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Local Notation ctx18 := (Q.ctx18 resv).
Local Notation N18 := DriverAstrInflateHeaderFiledAU.filed.
Local Notation room18 := Q.room18.
Local Notation st18 := (Q.st18 LR HP AI).
Local Notation mIH18 := Q.mIH18.
Lemma update : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (sv : list word)
      (hn hb pe pn pc me mn mc hid k : Z),
    ctx18 F FB sv -> N18 F FB RNG d s m sv hn hb pe pn pc me mn mc hid -> room18 d0 k d ->
    mem_inv psegsAUS m /\ AddrAUS.img_hi <= ac_s1 F
    /\ (exists j0 j1 j2 j3 j4 j5 j6 j7 : word,
          rw_cells psegsAUS m AddrAUS.d_ihdr [C8 j0; C8 j1; C8 j2; C8 j3; C4 j4; C4 j5; C4 j6; C4 j7])
    /\ rng RNG AddrAUS.d_ihdr 48 /\ rng RNG (ac_s1 F + 72) 16
    /\ rw_cells psegsAUS m (ac_s1 F + 72) [C8 (wz pe)] /\ rw_cells psegsAUS m (ac_s1 F + 80) [C8 (wz pn)]
    /\ forall m' : mem,
         rw_cells psegsAUS m' AddrAUS.d_ihdr
           [C8 (wz hb); C8 (wz pe); C8 (wz pn); C8 (wz pc); C4 (wz me); C4 (wz mn); C4 (wz mc); C4 (wz 0)] ->
         munch [(AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
         exists dI : DS,
           (forall s0 : PStateA, mIH18 hid d s0 = mret (DSL_OK, dI) s0)
           /\ exists hw' : word,
                st18 F FB RNG dI s m' sv hw'
                /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'
                /\ room18 d0 k dI.

Proof.
 intros F FB R d0 d s m sv hn hb pe pn pc me mn mc hid k
 (ctx & top & bk & len & reserved) (P & c & frames & vm & cast & pin & re & rn & rx & fp & inv & ((lo & mid & df) & c72 & c80 & c112) & fk) (room & gz & mf & di).
 set (G:=arm_ctxA F FB).
 pose proof (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB ctx bk)) as site.
 destruct (proj1 (MemInvAc_iff P HP AI G R d s m c) inv) as (la & lb & er & specific).
 pose proof specific as (_ & _ & _ & _ & _ & heap & table & _ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _).
 pose proof (cast _ _ _ _ _ table) as lib.
 assert (opened:MemInvAo LR HP AI G R d s m c la lb er).
 { destruct specific as (v & rel & wf & ch & scr & he & _ & rest). exact (conj v (conj rel (conj wf (conj ch (conj scr (conj he (conj lib rest))))))). }
 destruct lib as [lib _]. destruct lib as (ha & _ & ((ihdr & _) & _) & _). destruct ihdr as (a & b & n & q & e & j & t & pad & cells & size & _).
 pose proof ctx as (_ & floor & depth & up & ceil & _ & _ & alloc_top & _). unfold SAU_DS_FRAME,ARM_STACK_A in *. pose proof (@ATOP_lo rc) as mi0.
 pose proof fp as (sr & _ & ir & _).
 assert (ab:AddrAUS.img_hi<=ac_s1 F) by (unfold ATOP_MIN in *;lia).
 split;[exact valid|]. split;[exact ab|]. split.
 - exists (wz a),(wz b),(wz n),(wz q),(wz e),(wz j),(wz t),(le_bytes_to_word pad).
   eapply InitMem.rw_cells_recast;[exact cells|cbn;repeat (split;try exact I)| |reflexivity]. cbn [cells_bytes cbytes]. now rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.le4_of_bytes.
 - split;[eapply ExecF.rng_sub';[exact ir|];lia|]. split;[eapply ExecF.rng_sub';[exact sr|];lia|].
   split;[exact c72|]. split;[exact c80|]. intros mx rec mu mono checked.
   assert (physical:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateDictionarySlotA.heap_atA AI m la lb) by (exists (ac_L G),R,(psa_m s),(ac_lb G),(ac_fk G);exact heap).
   pose proof (pin m mx d (pws c) la lb table eq_refl eq_refl eq_refl eq_refl physical rec mu mono) as libx.
   destruct (DriverAstrInflateHeaderGlobalAU.minvo_ihdrA G R d s m mx c la lb er hid site opened mu mono checked libx) as (openedx & pr).
   assert (same:forall a,ac_s1 F <= a < 2^64 -> mx (Mem.wa a)=m (Mem.wa a)).
   { intros x hx;apply mu;rewrite Mem.wa_unsigned by lia;cbn [outside];intuition lia. }
   pose proof (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA LR HP AI F FB R d s m c la lb er ctx opened)) as apart.
   destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m mx apart pr same df fk) as (df' & fk').
   assert (cx:rw_cells psegsAUS mx (ac_s1 F+112) [C8 (wz hn)]).
   { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hinsPfA.rw_cells_agreeA;[exact c112|]. pose proof (rw_cells_bound _ _ _ _ c112) as limits. intros x hx;apply same;lia. }
   exists (sd_t d (zt_set_ihdr (d_t d) hid));split;[intros;reflexivity|].
   exists (wz hn). split.
   + exists c. eapply DriverAstrInflateHeaderFrameAU.complete;[exact ctx|exact top|exact fp| |exists lo,mid;exact df'|exact cx|exact fk'].
     apply (proj2 (MemInvAc_iff LR HP AI _ _ _ _ _ _));exists la,lb,er;exact openedx.
   + split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact pr];intros a0 inside;right;exact inside|]. split;[exact room|]. split;[exact gz|].
     split;[destruct mf;constructor;assumption|]. destruct di as [wf live arena empty byt ids]. constructor;try assumption. destruct wf;constructor;assumption.
Qed.
End Store.
