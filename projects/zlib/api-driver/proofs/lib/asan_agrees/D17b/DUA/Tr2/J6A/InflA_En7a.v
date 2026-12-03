(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                               = the r2 ASan edition of         (     )                      
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 23});
                   none. No statement line changed;      speed, proof only: the AmF5 assert and the slot sweep's closed premises run lia on a cleared context first, and the sweep is split into four sentences (do 15 x3 + repeat). Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver world: the loop without HNE-2 A7's NU premise (InflLoopTH6a),           *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_En7a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): the entry composed, from __asan_stack_malloc_0's return (en_SMRET,
   a0 = the fake frame or 0) to the first arm (pca_arm of s_entryM's mode): InflA_En1a's ia_en_fake / ia_en_real,
   InflA_En2a's ia_en2, InflA_En3a's ia_en3_t / ia_en3_n, InflA_En4a's ia_en4 and InflDisp6a's ia_disp, with CMEMA
   carried across every step (InflA_En6a's cmA_step, InflA_En5a's cmemA_mode) and LMEMA made at the end
   (lmemA_of_cmemA). The frame's pieces: hbuf's frame NF is the fake frame FK, or FA - 64 with FK = 0; the callees'
   sp CSP is FA, or FA - 64. The prologue up to the call is InflA_En1a's ia_en0; the call is stack_malloc's
   contract (the whole call, G6). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbRt6a IbFp6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMem6a InflMemS6a InflDisp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En1a InflA_En2a InflA_En3a InflA_En4a InflA_En5a InflA_En6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma s_entryM_cases : forall s,
  (is_mode s = TYPE /\ s_entryM s = iset_mode s TYPEDO) \/ (is_mode s <> TYPE /\ s_entryM s = s).
Proof.
  intros s. unfold s_entryM. destruct (Z.eqb_spec (is_mode s) TYPE) as [E|E]; [left | right]; split; auto.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Section Entry.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v).
  Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the cells the entry reads, from CMEMA (the icall at the call's start) *)
  Lemma cm_cells : forall s c M, CMEMA v s c M ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    cell s6a_segs M ZP 8 (I0 + 4) /\ cell s6a_segs M (ZP + 8) 4 (NI - 4) /\ cell s6a_segs M (ZP + 24) 8 P0
    /\ cell s6a_segs M (ZP + 32) 4 NO /\ cell s6a_segs M (ZP + 56) 8 S /\ cell s6a_segs M (ZP + 64) 8 ZA
    /\ cell s6a_segs M (ZP + 72) 8 ZF /\ cell s6a_segs M S 8 ZP /\ cell s6a_segs M (S + 8) 4 (is_mode s)
    /\ cell s6a_segs M (S + 96) 8 (is_hold s) /\ cell s6a_segs M (S + 104) 4 (is_bits s)
    /\ shz0 s6a_segs M ZP 112 /\ shz0 s6a_segs M S 7176.
  Proof.
    intros s c M HM Hni Hno Hai Hao.
    pose proof (cm_zs _ _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & _ & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
    pose proof (cm_sc _ _ _ _ HM) as Sc. pose proof (cm_sh _ _ _ _ HM) as (ZS & ZZ & _).
    rewrite Hni, Z.add_0_r in Z0. rewrite Hai in Z8. rewrite Hno, Z.add_0_r in Z24. rewrite Hao in Z32.
    pose proof (isl_strm _ _ _ _ _ _ _ Sc) as K0. rewrite Z.add_0_r in K0.
    pose proof (isl_mode _ _ _ _ _ _ _ Sc) as K8. pose proof (isl_hold _ _ _ _ _ _ _ Sc) as K80.
    pose proof (isl_bits _ _ _ _ _ _ _ Sc) as K88.
    exact (conj Z0 (conj Z8 (conj Z24 (conj Z32 (conj Z56 (conj Z64 (conj Z72 (conj K0 (conj K8 (conj K80 (conj K88 (conj ZZ ZS)))))))))))). 
  Qed.

  Local Ltac base C :=
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4); pose proof (ia_NF v C) as (CN1 & CN2 & CN3);
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3); pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3);
    pose proof (ia_S v C) as (CS1 & CS2 & CS3); pose proof (ia_I0 v C) as (CI1 & CI2 & CI3);
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3); pose proof (ia_flush v C) as Cfl;
    pose proof (ia_hooks v C) as (Ch1 & Ch2 & Ch3); pose proof (ia_FK v C) as CFK;
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _);
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2); unfold IA_SAVE, IA_NFR, IA_CSTK in *.

  Local Ltac hide H := let T := type of H in change (lhd T) in H.
  Local Ltac fr_ok := reflexivity.

  Lemma ia_entry : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                          (M : word -> option byte),
    ictxA v -> IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    (* zlib 1.4 (                 ): flush in s6 (x22, InflA_En1a.ia_en0); the dispatch stores frames 504 and 488 *)
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    exists R' M',
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R' (zw (pca_arm (is_mode (s_entryM s)))) M' s6a_rom)
      /\ LMEMA v (W1A s c) M' /\ LREGA_arm v (W1A s c) R' /\ cell s6a_segs M' (FA + 488) 8 (Z.shiftr (S + 108) 3)
      /\ cell s6a_segs M' (FA + 504) 8 (Z.shiftr (S + 56) 3)
      /\ agree_out (en_F v ++ [(S + 8, 4)]) M M' /\ (forall x, M x <> None -> M' x <> None).
  Proof.
    intros RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits Hni Hno Hai Hao.
    base C.
    assert (Hput : 0 <= ic_next_out c <= NO) by lia.
    (* the separations the walks take *)
    assert (DZF : ZP + 112 <= FA \/ FA + 536 <= ZP).
    { pose proof (apart_of_forall ZP 112 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (proj2 (ia_d_sZ v C x Hx)))) as K. lia. }
    assert (DSF : S + 7176 <= FA \/ FA + 536 <= S).
    { pose proof (apart_of_forall S 7176 FA sp ltac:(lia) ltac:(lia)
                    (fun x Hx => proj1 (proj2 (ia_d_sS v C x Hx)))) as K. lia. }
    assert (DZS : ZP + 112 <= S \/ S + 7176 <= ZP) by (pose proof (ia_d_ZS v C) as K; unfold sep in K; lia).
    assert (DNF : NF + 64 <= FA \/ FA + 536 <= NF) by (pose proof (ia_d_fN v C) as K; unfold IA_NFR in K; lia).
    assert (DNZ : NF + 64 <= ZP \/ ZP + 112 <= NF).
    { pose proof (apart_of_forall ZP 112 NF (NF + IA_NFR) ltac:(lia) ltac:(unfold IA_NFR; lia)
                    (fun x Hx => proj2 (proj2 (ia_d_sZ v C x Hx)))) as K. unfold IA_NFR in K. lia. }
    assert (DNS : NF + 64 <= S \/ S + 7176 <= NF).
    { pose proof (apart_of_forall S 7176 NF (NF + IA_NFR) ltac:(lia) ltac:(unfold IA_NFR; lia)
                    (fun x Hx => proj2 (proj2 (ia_d_sS v C x Hx)))) as K. unfold IA_NFR in K. lia. }
    assert (DCF : CSP <= FA \/ sp <= CSP - 16384) by (pose proof (ia_d_fC v C) as K; unfold IA_CSTK in K; lia).
    assert (AmF5 : amem_rng FA 536)
      by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    (* the footprint *)
    pose proof (fa_obj v RNG FP) as FO.
    assert (Rfr : rng RNG FA (sp - FA)) by (apply FO; left; reflexivity).
    assert (Rn : rng RNG NF 64) by (apply FO; right; left; reflexivity).
    assert (Rz : rng RNG ZP 112) by (apply FO; right; right; left; reflexivity).
    assert (Rs : rng RNG S 7176) by (apply FO; right; right; right; left; reflexivity).
    assert (Rcs : rng RNG (CSP - 16384) 16384) by (apply FO; right; right; right; right; left; reflexivity).
    assert (Rf5 : rng RNG FA 536) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (Rf2 : rng RNG FA 512) by (eapply rng_sub; [exact Rfr | lia | lia]).
    pose proof (fa_img v RNG FP) as Rimg.
    assert (Rns : rng RNG (NF / 2 ^ 3 + 2147450880) 8).
    { pose proof (sh_rng_div RNG NF IA_NFR (fa_sh v RNG FP NF IA_NFR (or_introl (or_intror (or_introl eq_refl)))))
        as H. unfold shlo, shln, IA_NFR in H.
      replace ((NF + 64 - 1) / 2 ^ 3 - NF / 2 ^ 3 + 1) with 8 in H; [exact H|].
      clear - CN3. Z.div_mod_to_equations. lia. }
    assert (Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14).
    { pose proof (sh_rng_div RNG ZP 112 (fa_sh v RNG FP ZP 112
                    (or_introl (or_intror (or_intror (or_introl eq_refl)))))) as H. unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      clear - CZ3. Z.div_mod_to_equations. lia. }
    assert (Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897).
    { pose proof (sh_rng_div RNG S 7176 (fa_sh v RNG FP S 7176
                    (or_introl (or_intror (or_intror (or_intror (or_introl eq_refl))))))) as H. unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      clear - CS3. Z.div_mod_to_equations. lia. }
    hide DZF; hide DSF; hide DZS; hide DNF; hide DNZ; hide DNS; hide DCF.
    (** H: stack_malloc's frame or the real stack; s7 = NF, sp = CSP, a0 = FK *)
    assert (H1 : exists R1 MH, mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R1 (zw en_H) MH s6a_rom)
               /\ getr R1 25 = zw NF /\ getr R1 2 = zw CSP /\ getr R1 10 = zw FK
               /\ (forall q, reg_in q [2; 11; 25]%bv = false -> getr R1 q = getr R q)
               /\ agree_out [(CSP - IA_CSTK, IA_CSTK)] M MH /\ (forall x, M x <> None -> MH x <> None)).
    { destruct HK as [(EK & EN & EC) | (EK & EN & EC)].
      - assert (W4 : forall x : word, FA - 4096 <= bv_unsigned x < FA - 4088 -> M x <> None).
        { intros x Hx. apply (cm_map_cs _ _ _ _ HM). unfold IA_CSTK. lia. }
        assert (R4 : rng RNG (FA - 4096) 8) by (eapply rng_sub; [exact Rcs | lia | lia]).
        destruct (ia_en_real M R FA RNG G2 ltac:(rewrite G10, EK; reflexivity) ltac:(lia) Fa2 W4 R4)
          as (R1 & MS & A23 & A2 & A10 & Fr).
        exists R1, (wbytes M (zw (FA - 4096)) (Z_to_le_bytes 8 0)). split; [exact MS|].
        split; [rewrite A23, EN; reflexivity|]. split; [rewrite A2, EC; reflexivity|].
        split; [rewrite A10, EK; reflexivity|]. split; [exact Fr|]. split.
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
          rewrite length_Z_to_le_bytes'. apply sub_franges_here; unfold IA_CSTK; lia.
        + intros x Hx. apply wbytes_grows. exact Hx.
      - destruct (ia_en_fake M R FK RNG G10 ltac:(lia)) as (R1 & MS & A23 & Fr).
        exists R1, M. split; [exact MS|]. split; [rewrite A23, EN; reflexivity|].
        split; [rewrite (Fr 2%bv eq_refl), G2, EC; reflexivity|]. split; [rewrite (Fr 10%bv eq_refl); exact G10|].
        split; [intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity|].
        split; [apply agree_out_refl | intros x Hx; exact Hx]. }
    destruct H1 as (R1 & MH & MS1 & A23 & A2 & A10 & Fr1 & AG1 & GR1).
    assert (WSH1 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MH x <> None)
      by (intros x Hx; apply GR1, WSH, Hx).
    assert (HMH : CMEMA v s c MH).
    { apply (cmA_step v s c M MH _ C HM AG1); [| exact GR1 | exact WSH | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. unfold en_F. cbn [in_franges].
      right; right; right; left. exact Hx. }
    (** T: the header, hbuf's shadow, the checks, frames 472 / 528 (zlib 1.4: frame 496 is part 4's) *)
    destruct (cm_cells s c MH HMH Hni Hno Hai Hao)
      as (D0 & D8 & D24 & D32 & D56 & D64 & D72 & DS0 & DS8 & DS80 & DS88 & DZZ & DZS').
    destruct (ia_en2 MH R1 FA NF ZP S ZA ZF (is_mode s) P0 (I0 + 4) RNG
                ltac:(rewrite (Fr1 9%bv eq_refl); exact G9) A23 ltac:(rewrite (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr1 21%bv eq_refl); exact G25) ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB in Am_Z; lia)
                ltac:(unfold amem_rng, SHB in Am_S; lia) ltac:(lia) ltac:(lia) ltac:(unfold MEM, SYNC in *; lia)
                ltac:(lia) ltac:(lia) DZF DSF DZS DNF DNZ DNS AmF5 Am_N Am_Z Am_S DZZ DZS' D64 D72 D56 DS0 DS8 D24 D0
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMH); lia) (cm_map_N _ _ _ _ HMH) WSH1
                Rf5 Rn Rns Rz Rs Rzsh Rsh)
      as (R2 & MT & MS2 & B24 & B23 & B5 & B6 & B7n & B17 & B15 & B16 & B14 & B1 & B30 & B11 & B12 & B13 & Fr2 & AG2
          & GR2 & K528 & K472 & KN0 & KN8 & KN16 & Shb).
    assert (WSH2 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MT x <> None)
      by (intros x Hx; apply GR2, WSH1, Hx).
    assert (HMT : CMEMA v s c MT).
    { apply (cmA_step v s c MH MT _ C HMH AG2); [| exact GR2 | exact WSH1 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. unfold IA_NFR.
      destruct Hx as [Hx|[Hx|[Hx|[Hx|[]]]]]; [left; lia | left; lia | right; left; lia | right; right; left; exact Hx]. }
    assert (E9 : getr R2 9 = zw FA) by (rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9).
    (** C: TYPE -> TYPEDO *)
    assert (H3 : exists R3 MC, mstepsF s6a_segs RNG (mkst R2 (zw en_T) MT s6a_rom) (mkst R3 (zw en_C) MC s6a_rom)
               /\ (forall q, reg_in q [11]%bv = false -> getr R3 q = getr R2 q)
               /\ CMEMA v (s_entryM s) c MC /\ agree_out [(S + 8, 4)] MT MC /\ (forall x, MT x <> None -> MC x <> None)).
    { pose proof (cm_sh _ _ _ _ HMT) as (ZST & _).
      destruct (s_entryM_cases s) as [(ET & Es) | (NT & Es)]; rewrite Es.
      - destruct (ia_en3_t MT R2 FA S (is_mode s) RNG E9 B1 B30 B11 B13 ltac:(lia) ltac:(unfold amem_rng, SHB in Am_S; lia)
                    ltac:(unfold MEM, SYNC in *; lia) DSF ZST K472
                    ltac:(intros x Hx; apply (cm_map_S _ _ _ _ HMT); lia) Rf5 Rs Rsh ET) as (R3 & MS & Fr).
        exists R3, (wbytes MT (zw (S + 8)) (Z_to_le_bytes 4 TYPEDO)). split; [exact MS|]. split; [exact Fr|].
        split; [exact (cmemA_mode v s c MT TYPEDO C HMT Hput)|]. split.
        + apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
          rewrite length_Z_to_le_bytes'. apply sub_franges_here; lia.
        + intros x Hx. apply wbytes_grows. exact Hx.
      - destruct (ia_en3_n MT R2 S (is_mode s) RNG B11 B13 ltac:(unfold MEM, SYNC in *; lia) NT) as (R3 & MS & Fr).
        exists R3, MT. split; [exact MS|]. split; [intros q _; apply Fr|]. split; [exact HMT|].
        split; [apply agree_out_refl | intros x Hx; exact Hx]. }
    destruct H3 as (R3 & MC & MS3 & Fr3 & HMC & AG3 & GR3).
    assert (WSH3 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MC x <> None)
      by (intros x Hx; apply GR3, WSH2, Hx).
    (** D: the CONST slots, the VAR cells, the C locals *)
    assert (Es1 : is_hold (s_entryM s) = is_hold s /\ is_bits (s_entryM s) = is_bits s
                  /\ HEAD <= is_mode (s_entryM s) <= MEM).
    { destruct (s_entryM_cases s) as [(ET & Es) | (NT & Es)]; rewrite Es.
      - split; [reflexivity|]. split; [reflexivity|]. cbn [is_mode iset_mode]. unfold TYPEDO, HEAD, MEM. lia.
      - split; [reflexivity|]. split; [reflexivity|]. exact Hm. }
    destruct Es1 as (Eh1 & Eb1 & Hm1).
    destruct (cm_cells (s_entryM s) c MC HMC Hni Hno Hai Hao)
      as (F0 & F8 & F24 & F32 & F56 & F64 & F72 & FS0 & FS8 & FS80 & FS88 & FZZ & FZS).
    destruct (ia_en4 MC R3 FA ZP S NF flush FK P0 NO (NI - 4) (is_hold (s_entryM s)) (is_bits (s_entryM s)) (I0 + 4) RNG
                ltac:(rewrite (Fr3 9%bv eq_refl); exact E9)
                ltac:(rewrite (Fr3 18%bv eq_refl), (Fr2 18%bv eq_refl), (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr3 21%bv eq_refl), (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G25)
                ltac:(rewrite (Fr3 25%bv eq_refl), (Fr2 25%bv eq_refl); exact A23)
                ltac:(rewrite (Fr3 22%bv eq_refl), (Fr2 22%bv eq_refl), (Fr1 22%bv eq_refl); exact G21)
                ltac:(rewrite (Fr3 10%bv eq_refl), (Fr2 10%bv eq_refl); exact A10)
                ltac:(rewrite (Fr3 5%bv eq_refl); exact B5) ltac:(rewrite (Fr3 14%bv eq_refl); exact B14)
                ltac:(rewrite (Fr3 6%bv eq_refl); exact B6) ltac:(rewrite (Fr3 17%bv eq_refl); exact B17)
                ltac:(rewrite (Fr3 15%bv eq_refl); exact B15) ltac:(rewrite (Fr3 16%bv eq_refl); exact B16)
                ltac:(rewrite (Fr3 1%bv eq_refl); exact B1) ltac:(rewrite (Fr3 30%bv eq_refl); exact B30)
                ltac:(rewrite (Fr3 7%bv eq_refl); exact B7n)
                ltac:(lia) ltac:(unfold amem_rng, SHB in Am_Z; lia) ltac:(unfold amem_rng, SHB in Am_S; lia)
                ltac:(lia) Cfl CFK ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Eh1; exact Hhold)
                ltac:(rewrite Eb1; exact Hbits) ltac:(lia) DZF DSF DZS AmF5 Am_Z Am_S FZZ FZS F32 F8 FS80 FS88
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMC); lia) Rf5 Rz Rs Rzsh Rsh)
      as (R4 & MD & MS4 & D7 & D31 & D28 & D27 & D20 & D19 & D29 & Fr4 & AG4 & GR4 & SL & K472D).
    assert (HMD : CMEMA v (s_entryM s) c MD).
    { apply (cmA_step v (s_entryM s) c MC MD _ C HMC AG4); [| exact GR4 | exact WSH3 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. destruct Hx as [Hx|[]]. left. lia. }
    assert (WSH4 : forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> MD x <> None)
      by (intros x Hx; apply GR4, WSH3, Hx).
    (* frames 472 / 528 and hbuf's shadow, carried to MD *)
    assert (DSF' : S + 7176 <= FA \/ sp <= S).
    { exact (apart_of_forall S 7176 FA sp ltac:(lia) ltac:(lia) (fun x Hx => proj1 (proj2 (ia_d_sS v C x Hx)))). }
    assert (DNF' : NF + 64 <= FA \/ sp <= NF) by (pose proof (ia_d_fN v C) as K; unfold IA_NFR in K; lia).
    assert (TC : forall o (w : nat) x, 0 <= o -> o + Z.of_nat w <= 536 -> ~ (8 < o + Z.of_nat w /\ o < 504) ->
                 cell s6a_segs MT (FA + o) w x -> cell s6a_segs MD (FA + o) w x).
    { intros o w x H0 H1 H2 Hc.
      apply (cell_agree_out _ _ _ _ _ _ _ AG4); [| lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. apply H2. lia.
      - apply (cell_agree_out _ _ _ _ _ _ _ AG3); [| lia | lia | exact Hc].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia. }
    assert (C472 : cell s6a_segs MD (FA + 472) 8 BAD).
    { apply K472D. apply (cell_agree_out _ _ _ _ _ _ _ AG3); [| lia | lia | exact K472].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. lia. }
    pose proof (TC 528 8%nat NF ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia) K528) as C528.
    pose proof (ia_nfr8 v C) as N8. unfold IA_NFR in N8.
    assert (ShbD : Arr.u8ro s6a_segs MD (shadow_of NF) ia_hbuf_sh).
    { apply (u8ro_agree _ _ _ _ _ _ AG4); [| apply (u8ro_agree _ _ _ _ _ _ AG3); [| exact Shb]].
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia.
      - intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS S 7176 NF 64 y Am_S Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia. }
    (** E: the dispatch to the first arm (zlib 1.4: it stores frames 504 and 488) *)
    pose proof (cm_sh _ _ _ _ HMD) as (ZSD & _).
    destruct (cm_cells (s_entryM s) c MD HMD Hni Hno Hai Hao)
      as (_ & _ & _ & _ & _ & _ & _ & _ & GS8 & _ & _ & _ & _).
    destruct (ia_disp RNG (is_mode (s_entryM s)) R4 MD FA S (I0 + 4) Hm1 (cm_rod _ _ _ _ HMD)
                ltac:(rewrite (Fr4 9%bv eq_refl), (Fr3 9%bv eq_refl); exact E9)
                ltac:(rewrite (Fr4 1%bv eq_refl), (Fr3 1%bv eq_refl); exact B1)
                ltac:(rewrite (Fr4 30%bv eq_refl), (Fr3 30%bv eq_refl); exact B30) D7 D31
                ltac:(lia) Fa2 ltac:(unfold amem_rng, SHB in Am_S; lia) CS3 ltac:(lia) ltac:(lia)
                (shz0_cell s6a_segs MD S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(unfold amem_rng, SHB in Am_S; lia) ZSD ltac:(lia)) GS8
                ltac:(apply (SL 440 (-16180)); unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(apply (SL 496 (I0 + 4)); unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right]))
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMD); lia)
                ltac:(intros x Hx; apply (cm_map_f _ _ _ _ HMD); lia) Rf2 Rs Rsh Rimg)
      as (R5 & MS5 & X26 & X23 & X12 & Fr5).
    set (M' := wbytes (wbytes MD (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                      (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))) in *.
    assert (AG5 : agree_out [(FA + 488, 24)] MD M').
    { subst M'. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes'; lia |].
      - apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
        rewrite length_Z_to_le_bytes'. apply sub_franges_here; lia.
      - rewrite length_Z_to_le_bytes'. apply sub_franges_here; lia. }
    assert (GR5 : forall x, MD x <> None -> M' x <> None)
      by (intros x Hx; subst M'; apply wbytes_grows, wbytes_grows; exact Hx).
    assert (HM' : CMEMA v (s_entryM s) c M').
    { apply (cmA_step v (s_entryM s) c MD M' _ C HMD AG5); [| exact GR5 | exact WSH4 | exact Hput].
      intros x Hx. cbn [in_franges] in Hx. unfold en_F. cbn [in_franges]. destruct Hx as [Hx|[]]. left. lia. }
    (* a cell of MD away from frames 488 and 504 is a cell of M' *)
    assert (T5 : forall o x, 0 <= o -> (o + 8 <= 488 \/ 496 <= o /\ o + 8 <= 504 \/ 512 <= o) -> o + 8 <= 536 ->
                 cell s6a_segs MD (FA + o) 8 x -> cell s6a_segs M' (FA + o) 8 x).
    { intros o x H0 H1 H2 Hc. subst M'.
      apply cell_write_other; [| lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
      - apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite length_Z_to_le_bytes'; cbn; lia |].
        rewrite length_Z_to_le_bytes'. cbn. lia.
      - rewrite length_Z_to_le_bytes'. cbn. lia. }
    (* everything the entry changed, at once *)
    assert (AGA : agree_out [(CSP - 16384, 16384); (FA + 8, 528); (NF, 24); (shadow_of NF, 8); (S + 8, 4)] M M').
    { apply (agree_out_trans _ M MH M'); [apply (agree_out_weaken _ _ _ _ AG1); intros x Hx; cbn [in_franges] in *; unfold IA_CSTK in Hx;
                                          clear - Hx; lia|].
      apply (agree_out_trans _ MH MT M'); [apply (agree_out_weaken _ _ _ _ AG2); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_trans _ MT MC M'); [apply (agree_out_weaken _ _ _ _ AG3); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_trans _ MC MD M'); [apply (agree_out_weaken _ _ _ _ AG4); intros x Hx; cbn [in_franges] in *;
                                           clear - Hx; lia|].
      apply (agree_out_weaken _ _ _ _ AG5). intros x Hx. cbn [in_franges] in *. clear - Hx. lia. }
    exists R5, M'.
    split.
    { eapply mstepsF_trans; [exact MS1|]. eapply mstepsF_trans; [exact MS2|].
      eapply mstepsF_trans; [exact MS3|]. eapply mstepsF_trans; [exact MS4|]. exact MS5. }
    split.
    { unfold W1A. apply (lmemA_of_cmemA v (s_entryM s) c _ M' HM'); cbn [ir_put ir_next ir_out ir_ret].
      - split.
        + intros r o Hin. pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE.
          apply (cell_agree_out _ _ _ _ _ _ _ AGA); [| lia | lia | exact (Csv r o Hin)].
          intros y Hy Hin'. cbn [in_franges] in Hin'.
          pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(cbn in Hy; lia)) as K.
          rewrite N8 in K. unfold lhd in DCF. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
        + intros o c0 Hin. unfold ia_fslots in Hin. cbn [In] in Hin.
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right])]
                         | exact C472 | exact C528 ]
                  |]).
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right])]
                         | exact C472 | exact C528 ]
                  |]).
          do 15 (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right])]
                         | exact C472 | exact C528 ]
                  |]).
          repeat (destruct Hin as [Hin|Hin];
                  [injection Hin as <- <-; apply T5; [first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] | first [ (clear - Fa2; lia) | lia ] |];
                   first [ solve [apply SL; unfold en_cslots; cbn [In]; repeat (first [left; reflexivity | right])]
                         | exact C472 | exact C528 ]
                  |]).
          contradiction.
      - rewrite Hno, Z.add_0_r. apply T5; [lia | lia | lia |].
        apply SL. unfold en_cslots. cbn [In]. repeat (first [left; reflexivity | right]).
      - rewrite Hni. apply T5; [lia | lia | lia |].
        apply SL. unfold en_cslots. cbn [In]. repeat (first [left; reflexivity | right]).
      - rewrite Hao. apply T5; [lia | lia | lia |].
        apply SL. unfold en_cslots. cbn [In]. repeat (first [left; reflexivity | right]).
      - unfold Z_OK. apply T5; [lia | lia | lia |].
        apply SL. unfold en_cslots. cbn [In]. repeat (first [left; reflexivity | right]).
      - apply (u8ro_agree _ _ _ _ _ _ AG5); [| exact ShbD].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn [length ia_hbuf_sh map Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        pose proof (no_shadow_inS FA (sp - FA) NF 64 y Am_F Am_N ltac:(lia) ltac:(lia)) as K. rewrite N8 in K. lia.
      - reflexivity. }
    split.
    { unfold LREGA_arm, LFIXA, LVARSA, W1A. cbn [w_r ir_next ir_have ir_left ir_hold ir_bits].
      rewrite Hni, Hai, Hao.
      (* each register back to the step that set it *)
      repeat match goal with |- _ /\ _ => split end.
      all: lazymatch goal with
           | |- getr _ ?n = _ =>
               first [ exact X26 | exact X23 | exact X12
                     | rewrite (Fr5 n eq_refl);
                       first [ exact D7 | exact D31 | exact D28 | exact D27 | exact D20 | exact D19 | exact D29
                             | rewrite (Fr4 n eq_refl), (Fr3 n eq_refl);
                               first [ exact E9 | exact B24 | exact B1 | exact B30
                                     | rewrite (Fr2 n eq_refl);
                                       first [ exact A2 | exact A23 | exact A10
                                             | rewrite (Fr1 n eq_refl);
                                               first [exact G8 | exact G18 | exact G25 | exact G3 | exact G4] ] ] ] ]
           end. }
    split.
    { subst M'. rewrite Z.shiftr_div_pow2 by lia. apply cell_write_same; [lia | cbn; lia]. }
    split.
    { subst M'. rewrite Z.shiftr_div_pow2 by lia.
      apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia
                              | rewrite length_Z_to_le_bytes'; cbn; lia | rewrite length_Z_to_le_bytes'; cbn; lia]. }
    split.
    { apply (agree_out_weaken _ _ _ _ AGA). intros x Hx. unfold en_F. cbn [in_franges app] in Hx |- *. unfold IA_NFR, IA_CSTK.
      clear - Hx Fa1 Csp1. lia. }
    intros x Hx. apply GR5, GR4, GR3, GR2, GR1, Hx.
  Qed.
End Entry.
End FXG.
