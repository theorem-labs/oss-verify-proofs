(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressHookStmtA UncompressInflateStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2 SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require InflCtx6a InflMem6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressTraceA.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation uchain := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uchain.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_U.
#[local] Abbreviation AMALLOC_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC.
#[local] Abbreviation UDEPTH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.UDEPTH.

 
Lemma uchain_len_leA : forall (m : mem) top pc prev frame k tr, uchain m top pc prev frame k tr -> (length tr <= k)%nat.
Proof.
  intros m top pc prev frame k tr H.
  induction H as [prev frame k Hn | prev frame k fp ra H1 H2 H3 H4 B1 B2 Hra
                 | prev frame k fp ra tr H1 H2 H3 H4 B1 B2 Hra Hfp HC IH]; cbn [length]; [lia| lia|].
  destruct (Z.eqb_spec ra pc) as [E|N]; cbv iota in IH |- *; cbn [app length]; lia.
Qed.

 
Lemma bytes_at_of_rdnA : forall (m : mem) n a bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn psegsAS m (wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  bytes_at psegsAS m a bs.
Proof.
  intros m n. induction n as [|n IH]; intros a bs H A0 AN.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn [length]; lia|]. intros i Hi; cbn [length] in Hi; lia.
  - cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn] in H.
    destruct (match m (wa a) with Some b => Some b
              | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.seg_rom psegsAS (wa a) end) as [b|] eqn:E;
      [|discriminate].
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn psegsAS m (wa a + 1) n) as [r|] eqn:R; [|discriminate].
    injection H as <-.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_succ in R.
    pose proof (IH (a + 1) r R ltac:(lia) ltac:(lia)) as (_ & BL & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.seg_rom in E. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn [length] in Hi. lia.
Qed.

 
Lemma bytes_le8_of_cellA : forall (M : mem) a (w : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs M a 8
    (bv_unsigned w) -> 0 <= a -> a + 8 <= 2 ^ 64 ->
  bytes_at psegsAS M a (le8 w).
Proof.
  intros M a w H A0 A8. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell in H.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2.word_to_le_bytes_zw 8 (bv_unsigned w)) in H by lia.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw in H. rewrite Z_to_bv_bv_unsigned in H.
  apply (bytes_at_of_rdnA M 8 a); [exact H| lia| cbn; lia].
Qed.

 
Lemma uw_record_of_lmemaA : forall `{rc : runConstT} v w (M : mem),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ictxA v ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.LMEMA v w M ->
  bytes_at psegsAS M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - 16)
    (le8 (getr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_R0 v) (Z_to_bv 5 8)))
  /\ bytes_at psegsAS M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - 8)
       (le8 (getr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_R0 v) (Z_to_bv 5 1))).
Proof.
  intros rc v w M ICX LM.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.la_fr v w M LM) as (SV & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ia_sp v ICX) as (SPL & SPH & _ & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE in SPL.
  split.
  - pose proof (SV 8 624 ltac:(cbn; tauto)) as C.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE + 624)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - 16) in C
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE; lia).
    apply bytes_le8_of_cellA; [exact C| lia| lia].
  - pose proof (SV 1 632 ltac:(cbn; tauto)) as C.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE + 632)
      with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.ca_sp v - 8) in C
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE; lia).
    apply bytes_le8_of_cellA; [exact C| lia| lia].
Qed.



Lemma keep_above_of_agreeA : forall (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges) (m M : mem) sp0 top,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F m M -> Forall (fun r => fst r + snd r <= sp0) F ->
  0 <= sp0 -> top <= 2 ^ 64 ->
  forall a, sp0 <= a < top -> M (wa a) = m (wa a).
Proof.
  intros F m M sp0 top AG FE S0 T64 a Ha.
  apply AG. rewrite wa_unsigned by lia.
  clear AG. induction FE as [|[lo n] F' H1 _ IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]; [tauto|].
  cbn [fst snd] in H1. intros [X|X]; [lia| exact (IH X)].
Qed.

 
Lemma upw_mra_eqA : UncompressInflateStmtA.UPW_MRA = A_updwinStmt.A_UW_RA_ZA.
Proof. reflexivity. Qed.

 
Theorem uw_chainZA : forall `{rc : runConstT} (m0 M : mem) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout)
    (RNG : footprint) (lo sp0 csp : Z) (s0 ra : word) (CT : list Z),
   
  uchain m0 (al_top L) AMALLOC_PC sp0 (bv_unsigned s0) (UDEPTH - 1) CT ->
  In ([AMALLOC_PC; UncompressInflateStmtA.UPW_MRA; bv_unsigned ra] ++ CT) (al_U L) ->
  bv_unsigned s0 <> sp0 + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  sp0 mod 16 = 0 -> sp0 + 16 < al_top L -> al_top L <= 2 ^ 47 -> rng RNG lo (al_top L - lo) ->
   
  0 <= csp -> csp < sp0 ->
   
  bytes_at psegsAS M (sp0 - 16) (le8 s0) -> bytes_at psegsAS M (sp0 - 8) (le8 ra) ->
  (forall a, sp0 <= a < al_top L -> M (wa a) = m0 (wa a)) ->
  exists tr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw M L RNG lo AMALLOC_PC (wz csp) (wz sp0)
               (wz A_updwinStmt.A_UW_RA_ZA) tr.
Proof.
  intros rc m0 M L RNG lo sp0 csp s0 ra CT UC UIN S8 RA4 RAN SP16 STOP T47 FSTK C0 CSP BS0 BRA KEEP.
  pose proof (uchain_len_leA _ _ _ _ _ _ _ UC) as LEN.
  exists ([bv_unsigned ra] ++ CT).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw. left.
  rewrite !unsigned_lit by (unfold A_updwinStmt.A_UW_RA_ZA; lia).
  split; [lia|].
  split.
  -  
    change UDEPTH with (S (UDEPTH - 1)).
    replace ([bv_unsigned ra] ++ CT) with ((if bv_unsigned ra =? AMALLOC_PC then [] else [bv_unsigned ra]) ++ CT)
      by (destruct (Z.eqb_spec (bv_unsigned ra) AMALLOC_PC); [contradiction| reflexivity]).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.uc_step M (al_top L) AMALLOC_PC csp sp0 (S (UDEPTH - 1))
             (bv_unsigned s0) (bv_unsigned ra) CT); [lia| lia| Z.div_mod_to_equations; lia| lia
             | rewrite Z_to_bv_bv_unsigned; exact BS0| rewrite Z_to_bv_bv_unsigned; exact BRA
             | pose proof (bv_unsigned_in_range _ ra) as RR; unfold bv_modulus in RR; lia
             | pose proof (bv_unsigned_in_range _ s0) as RR; unfold bv_modulus in RR; lia|].
    destruct (Z.eqb_spec (bv_unsigned ra) AMALLOC_PC) as [E|_]; [contradiction|]. cbn [Nat.pred].
    eapply UncompressTraceA.uchain_keep_aboveA; [exact UC| Z.div_mod_to_equations; lia| exact S8|].
    intros a Ha. apply KEEP. exact Ha.
  - split; [cbn [app length]; cbn in LEN; lia|].
    split; [| exact FSTK].
    rewrite upw_mra_eqA in UIN. exact UIN.
Qed.



Theorem zchainA : forall `{rc : runConstT} (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (RNG : footprint)
    (m M : mem) (lo : Z) (ra sp s0 : word),
  1024 <= bv_unsigned sp -> al_top L <= 2 ^ 47 ->
  4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp + 16 < al_top L ->
  (exists CT, uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) (UDEPTH - 1) CT
     /\ In ([AMALLOC_PC; UncompressInflateStmtA.UPW_MRA; bv_unsigned ra] ++ CT) (al_U L)) ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> bv_unsigned sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs M
    (bv_unsigned sp - 16) 8 (bv_unsigned s0) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Segs6a.s6a_segs M
    (bv_unsigned sp - 8) 8 (bv_unsigned ra) ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x < al_top L -> M x = m x) ->
  rng RNG lo (al_top L - lo) ->
  exists tr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw M L RNG lo AMALLOC_PC
               (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.fa_ofA (bv_unsigned sp) - 112))
               (wz (bv_unsigned sp)) (wz A_updwinStmt.A_UW_RA_ZA) tr.
Proof.
  intros rc L RNG m M lo ra sp s0 SPL T47 RA4 RAN STOP (CT & UC & UIN) S8 SP16 C0 C8 KEEP FSTK.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflMem6a.fa_ofA_bounds (bv_unsigned sp)) as (Fa1 & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.IA_SAVE in Fa1.
  apply (uw_chainZA m M L RNG lo (bv_unsigned sp) _ s0 ra CT UC UIN S8 RA4 RAN SP16 STOP T47 FSTK); [lia| lia| | |].
  - apply bytes_le8_of_cellA; [exact C0| lia| lia].
  - apply bytes_le8_of_cellA; [exact C8| lia| lia].
  - intros a Ha. apply KEEP. rewrite wa_unsigned by lia. exact Ha.
Qed.
