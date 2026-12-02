(*            (shared C5               , rules               ):                           ,                 11-15 text                    (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* ZIB_A, A-CB (g-residue,           ): the ASan twin of              in() answers nothing at one of inflateBack's
   PULL points, so the walk goes to in()'s refusal stub (+0x2758: have = 0, next = NULL, s3 = s6 = Z_BUF_ERROR) and on
   to inf_leave. Every PULL is `mv a0,s9 (or s11); mv a1,s7; ld a2,432(s1); jalr a2; mv s5,a0; bnez a0,..; j +0x2758`,
   so each site gives its own return path to the stub (RF below, which may write s5). ib_in runs on the callees'
   stack (its ra slot at CSP - 8), and its checks read the ctx's and next's shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** two ranges with no common point are apart, as an interval disjunction *)
Lemma ptw_iv : forall a n b m, 0 < n -> 0 < m ->
  (forall x, a <= x < a + n -> ~ (b <= x < b + m)) -> a + n <= b \/ b + m <= a.
Proof.
  intros a n b m Hn Hm H.
  destruct (Z_lt_le_dec b a) as [L|L].
  - pose proof (H a ltac:(lia)). lia.
  - destruct (Z_lt_le_dec b (a + n)) as [L2|L2]; [|lia].
    exfalso. apply (H b); lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition pcb_innull : Z := (addr! (AddrA.f_inflateBack + 0x2720)).
Definition ifl_C : cfg := CFG [] [] [] [pcb_leave] [].

(** the refusal stub: have = 0, next = NULL (at s7 = NF + 32), s3 = s6 = Z_BUF_ERROR, on to inf_leave *)
Lemma in_fail_run : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (nx : Z),
  getr R 23 = zw nx -> 0 < nx < 2 ^ 59 -> (forall x : word, nx <= bv_unsigned x < nx + 8 -> M x <> None) ->
  rng RNG nx 8 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_innull) M s6a_rom)
                   (mkst R' (zw pcb_leave) (wbytes M (zw nx) (Z_to_le_bytes 8 0)) s6a_rom)
    /\ getr R' 21 = zw 0 /\ getr R' 24 = zw (-5) /\ getr R' 19 = zw (-5)
    /\ (forall q, reg_in q [24; 21; 19]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R nx H23 Hnx WN Rn. unfold pcb_innull, pcb_leave. symex_pc_lit.
  symexF s6a_segs ifl_C 10%nat (@nil bool) (@nil (option expr)) [(23, EVar 32%nat)] [(32%nat, 2 ^ 59)]
    NoRegions [nx] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2720))) M s6a_rom) R' HR Hfr Hms.
  all: try lia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-INFAIL" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMSF" T end; fail]|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** zlib 1.4 (unit-d           ): the second refusal stub + 0x2750, the one STORED's and TYPE's in() sites jump to:
    the same four stores as + 0x2720, then `ld s6,264(s1)` (frame 264 = strm), on to inf_leave *)
Definition pcb_innull2 : Z := (addr! (AddrA.f_inflateBack + 0x2750)).

Lemma in_fail_run2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (nx FA ZP : Z),
  getr R 23 = zw nx -> getr R 9 = zw FA -> 0 < nx < 2 ^ 59 -> 0 < FA < 2 ^ 59 -> 0 <= ZP < 2 ^ 63 ->
  (forall x : word, nx <= bv_unsigned x < nx + 8 -> M x <> None) ->
  (nx + 8 <= FA + 264 \/ FA + 272 <= nx) -> cell s6a_segs M (FA + 264) 8 ZP ->
  rng RNG nx 8 -> rng RNG FA 472 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcb_innull2) M s6a_rom)
                   (mkst R' (zw pcb_leave) (wbytes M (zw nx) (Z_to_le_bytes 8 0)) s6a_rom)
    /\ getr R' 21 = zw 0 /\ getr R' 24 = zw (-5) /\ getr R' 19 = zw (-5) /\ getr R' 22 = zw ZP
    /\ (forall q, reg_in q [24; 21; 19; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R nx FA ZP H23 H9 Hnx HFA HZ WN Dnf C264 Rn Rf. unfold pcb_innull2, pcb_leave. symex_pc_lit.
  symexF s6a_segs ifl_C 10%nat (@nil bool) [RVal (EVar 34%nat)] [(23, EVar 32%nat); (9, EVar 33%nat)]
    [(32%nat, 2 ^ 59); (33%nat, 2 ^ 59); (34%nat, 2 ^ 63)]
    NoRegions [nx; FA; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x2750))) M s6a_rom) R' HR Hfr Hms.
  all: try lia.
  all: try sep_solve.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-INFAIL2" G end.
  exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMSF2" T end; fail]|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Section InNull.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Local Abbreviation CSP := (bc_CSP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation NF := (bc_NF v).

  (* the common part: in() over the ctx on the callees' stack, and the memory it leaves when it answers nothing (only
     its ra slot) *)
  Lemma in_null_call : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) -> IBMEM v (bset_w bx w) I M -> getr R 2 = zw CSP ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R2, mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom)
                      (mkst R2 (zw ra) (wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) s6a_rom)
      /\ getr R2 10 = zw 0 /\ (forall k, reg_in k [10; 12; 13; 14; 15; 16; 17]%bv = false -> getr R2 k = getr R k).
  Proof.
    intros ra bx w I R M RET HM G2 G10 G11 G1 Hn Hz.
    pose proof (bx_CP v C) as (CC1 & CC2 & CC3). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & _).
    pose proof (bm_ctx _ _ _ _ HM) as (Cinp & Cinn & Csrv & _). cbn [bset_w b_i b_o] in Cinn, Csrv.
    pose proof (bm_sh _ _ _ _ HM) as (G1s & G2s & _ & _ & Zc & _ & _ & _ & _ & _ & _ & Nsh & _).
    unfold IB_CSTK, IB_NFR in *.
    assert (Hnpa : (NF + 32) mod 8 = 0).
    { rewrite Zplus_mod. replace (NF mod 8) with 0; [reflexivity|].
      rewrite <- (Z.mod_mod NF 8) by lia. replace NF with (32 * (NF / 32) + NF mod 32) at 1 by (symmetry; apply Z.div_mod; lia).
      rewrite CNF3. Z.div_mod_to_equations. lia. }
    (* the separations ib_in_run asks for, from the context's pointwise ones and the layout *)
    assert (DCs : CSP <= CP \/ CP + 48 <= CSP - 8).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (CSP - 16384 <= x < CSP - 16384 + 16384)).
      { intros x Hx. pose proof (proj1 (bx_d_sC v C x Hx)) as H. unfold IB_CSTK in H. lia. }
      pose proof (ptw_iv CP 48 (CSP - 16384) 16384 ltac:(lia) ltac:(lia) P). lia. }
    assert (DNs : CSP <= NF + 32 \/ NF + 32 + 8 <= CSP - 8) by (pose proof (bx_d_NC v C); unfold IB_CSTK, IB_NFR in *; lia).
    assert (DCN : CP + 48 <= NF + 32 \/ NF + 32 + 8 <= CP).
    { assert (P : forall x, CP <= x < CP + 48 -> ~ (NF <= x < NF + 64)).
      { intros x Hx. pose proof (proj2 (proj2 (bx_d_sC v C x Hx))) as H. unfold IB_NFR in H. lia. }
      pose proof (ptw_iv CP 48 NF 64 ltac:(lia) ltac:(lia) P). lia. }
    assert (Sc : forall y, shadow_of CP <= y < shadow_of CP + Z.of_nat (nshz CP 48) ->
                  ~ (CSP - 16384 <= y < CSP - 16384 + 16384) /\ ~ (CP <= y < CP + 48)).
    { intros y Hy. split.
      - intros Hin. apply (ShadowSym.shadow_rng_apart (CSP - 16384) 16384 CP 48 Am_C Am_P ltac:(lia) y Hy). left. exact Hin.
      - intros Hin. apply (ShadowSym.shadow_rng_apart CP 48 CP 48 Am_P Am_P ltac:(lia) y Hy). left. exact Hin. }
    assert (N6 : Z.of_nat (nshz CP 48) = 6).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. replace (CP + 48 - 1) with (CP + 47) by lia.
      rewrite (ShadowSym.shr3_add_off CP 47 CC3). change (47 / 8) with 5. rewrite Z2Nat.id by lia. lia. }
    rewrite N6 in Sc.
    assert (D4 : shadow_of CP + 6 <= CSP - 8 \/ CSP <= shadow_of CP).
    { pose proof (Sc (shadow_of CP) ltac:(lia)) as (S1 & _). pose proof (Sc (shadow_of CP + 5) ltac:(lia)) as (S2 & _).
      lia. }
    assert (D6 : shadow_of CP + 6 <= CP \/ CP + 48 <= shadow_of CP).
    { pose proof (Sc (shadow_of CP) ltac:(lia)) as (_ & S1). pose proof (Sc (shadow_of CP + 5) ltac:(lia)) as (_ & S2).
      lia. }
    pose proof (shadow_apart_or NF 64 (CSP - 16384) 16384 (NF + 32) Am_N Am_C ltac:(lia)) as D5.
    pose proof (shadow_apart_or NF 64 CP 48 (NF + 32) Am_N Am_P ltac:(lia)) as D7.
    assert (Hcp59 : CP + 48 < 2 ^ 59) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    destruct (ib_in_run RNG M R CSP CP (NF + 32) (bc_INP v) (fst (b_i bx)) (snd (b_i bx)) _
                G10 G11 G1 RET G2 ltac:(lia) CC3 ltac:(lia) ltac:(lia) Hnpa ltac:(lia) ltac:(lia) CC'3
                ltac:(lia) Hz Cinp Cinn Csrv G1s G2s Zc Nsh DCs DNs DCN D4 ltac:(lia) D6 ltac:(lia)
                ltac:(intros x Hx; apply (bm_map_cs _ _ _ _ HM); unfold IB_CSTK; lia)
                ltac:(intros x Hx; apply (bm_map_C _ _ _ _ HM); lia)
                ltac:(intros x Hx; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_cstk16 v RNG FP C) (fp_CP v RNG FP) (fp_nfslot v RNG FP) (fp_img v RNG FP) (fp_shCP v RNG FP C)
                (fp_shNF v RNG FP C))
      as (R2 & MS2 & R2_10 & FR2).
    assert (EM : ibin_mem M CSP (zw ra) CP (NF + 32) (bc_INP v) (fst (b_i bx)) (snd (b_i bx))
                 = wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))).
    { revert Hn. unfold ibin_mem. destruct (b_i bx) as [[|] [|x bs]]; cbn; intros Hn; try reflexivity. discriminate Hn. }
    rewrite EM in MS2. rewrite <- surjective_pairing, Hn in R2_10.
    exists R2. split; [exact MS2|]. split; [exact R2_10 | exact FR2].
  Qed.

  (** in() answered nothing at a PULL point: its site's return path (RF) to the stub, the stub, inf_leave with
      ret = Z_BUF_ERROR; the walk state is null_in's *)
  Lemma ib_in_null_at : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw pcb_innull) M0 s6a_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    (* zlib 1.4, "IBFIX set": the stub + 0x2720 leaves s6 alone, and inf_leave stores through it, so s6 = strm
       is a premise here (IBFIX) and the post keeps it *)
    IBMEM v (bset_w bx w) I M -> IBFIX v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (fa_of (bc_sp v) + 392) 8 (ir_left (w_r w)) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIX v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ cell s6a_segs M' (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 19 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 24 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then Z_BUF_ERROR
                          else ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR))).
  Proof.
    intros ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4 & F22).
    destruct (in_null_call ra bx w I R M RET HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) in *.
    destruct (RF M1 R2 R2_10) as (R3 & MS3 & FR3).
    unfold IB_CSTK, IB_NFR in *.
    destruct (in_fail_run RNG M1 R3 (NF + 32) ltac:(rewrite FR3, FR2 by reflexivity; exact F23) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                (fp_nfslot v RNG FP))
      as (R4 & MS4 & R4_21 & R4_19 & R4_22 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw ra))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      pose proof (bx_d_fC v C). pose proof (bx_d_fN v C). unfold IB_CSTK, IB_NFR, IB_SAVE in *.
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_22 | exact R4_19].
  Qed.

  (** zlib 1.4 (unit-d           ): the same through the second stub (+ 0x2750: STORED's and TYPE's sites), which
      also reloads s6 from frame 264 (strm; IbCtx6a's ib_fslots) *)
  Lemma ib_in_null_at2 : forall (ra : Z) (bx : ibst) (w : iw) (I : Z) (R : bvmap 5 word) (M : word -> option byte),
    ret_ok (zw ra) ->
    (forall (M0 : word -> option byte) (R0 : bvmap 5 word), getr R0 10 = zw 0 ->
       exists R0', mstepsF s6a_segs RNG (mkst R0 (zw ra) M0 s6a_rom) (mkst R0' (zw pcb_innull2) M0 s6a_rom)
                   /\ (forall q, reg_in q [21]%bv = false -> getr R0' q = getr R0 q)) ->
    IBMEM v (bset_w bx w) I M -> IBFIXL v R -> ir_have (w_r w) = 0 ->
    cell s6a_segs M (fa_of (bc_sp v) + 392) 8 (ir_left (w_r w)) ->
    getr R 10 = zw CP -> getr R 11 = zw (NF + 32) -> getr R 1 = zw ra ->
    snd (ZArmsGen.ib_in (b_i bx)) = [] -> zlength (snd (b_i bx)) < 2 ^ 31 ->
    exists R' M', mstepsF s6a_segs RNG (mkst R (zw AddrA.f_ib_in) M s6a_rom) (mkst R' (zw pcb_leave) M' s6a_rom)
      /\ ib_mframe v M M'
      /\ IBMEM v (mkB (set_ret (null_in w) Z_BUF_ERROR) (b_i bx) (b_o bx)) 0 M' /\ IBFIX v R'
      /\ IBVARSL v (set_ret (null_in w) Z_BUF_ERROR) R'
      /\ cell s6a_segs M' (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 19 = zw (ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)))
      /\ getr R' 24 = zw (if ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR)) =? Z_STREAM_END then Z_BUF_ERROR
                          else ir_ret (w_r (set_ret (null_in w) Z_BUF_ERROR))).
  Proof.
    intros ra bx w I R M RET RF HM HF Hh0 CL G10 G11 G1 Hn Hz.
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof HF as (F2 & F8 & F9 & F23 & F24 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as (_ & Fsl).
    assert (C264 : cell s6a_segs M (fa_of (bc_sp v) + 264) 8 (bc_ZP v)).
    { apply Fsl. unfold ib_fslots. cbn [In]. repeat (first [left; reflexivity | right]). }
    destruct (in_null_call ra bx w I R M RET HM F2 G10 G11 G1 Hn Hz) as (R2 & MS2 & R2_10 & FR2).
    set (M1 := wbytes M (zw (CSP - 8)) (Z_to_le_bytes 8 (bv_unsigned (zw ra)))) in *.
    destruct (RF M1 R2 R2_10) as (R3 & MS3 & FR3).
    pose proof (bx_d_fC v C) as DfC. pose proof (bx_d_fN v C) as DfN.
    unfold IB_CSTK, IB_NFR, IB_SAVE in *.
    assert (C264' : cell s6a_segs M1 (fa_of (bc_sp v) + 264) 8 (bc_ZP v)).
    { subst M1. apply cell_write_other; [exact C264 | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    destruct (in_fail_run2 RNG M1 R3 (NF + 32) (fa_of (bc_sp v)) (bc_ZP v)
                ltac:(rewrite FR3, FR2 by reflexivity; exact F23) ltac:(rewrite FR3, FR2 by reflexivity; exact F9)
                ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros x Hx; apply wbytes_grows, (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia)
                ltac:(lia) C264' (fp_nfslot v RNG FP) (fp_frame472 v RNG FP C))
      as (R4 & MS4 & R4_21 & R4_24 & R4_19 & R4_22 & FR4).
    set (M' := wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 8 0)).
    exists R4, M'.
    split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4))|].
    split.
    { split; [intros x Hx; apply wbytes_grows, wbytes_grows, Hx|].
      intros x X1 X2 X3 X4 X5 X6 X7 X8. subst M' M1.
      rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try reflexivity; unfold IB_CSTK, IB_SAVE, IB_NFR in *; lia. }
    split.
    { subst M'. pose proof (ibmem_cslot v _ I M (CSP - 8) (Z_to_le_bytes 8 (bv_unsigned (zw ra))) C HM
                              ltac:(unfold IB_CSTK; lia) ltac:(rewrite length_Z_to_le_bytes; cbn; lia)) as HM1.
      exact (ibmem_null v (bset_w bx w) I M1 Z_BUF_ERROR C HM1). }
    split.
    { (* zlib 1.4, "IBFIX set": the stub's `ld s6,264(s1)` gives s6 = strm *)
      unfold IBFIX. rewrite !FR4, !FR3, !FR2 by reflexivity. repeat split; assumption. }
    split.
    { unfold IBVARSL. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_have]. exact R4_21. }
    split.
    { subst M' M1. cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_left].
      apply cell_write_other; [apply cell_write_other; [exact CL | ..] | ..];
        rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
    cbn [set_ret null_in w_r wset_r wset_c irset_ret irset_have irset_next ir_ret]. unfold Z_BUF_ERROR, Z_STREAM_END.
    split; [exact R4_19 | exact R4_24].
  Qed.
End InNull.
End FXG.
