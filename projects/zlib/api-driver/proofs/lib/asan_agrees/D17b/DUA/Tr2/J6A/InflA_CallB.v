(*                                  (b) for J6A: tail_retA reads the frame facts off InflCallC.lfix's record (loop_postA's memory at a return) *)
(*                    driver world: the loop without HNE-2 A7's NU premise (InflLoopTH6a),           *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallB.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R (g-residue,           ): the whole call's tail after the loop, on the fake-frame path
   (use-after-return on, a free class-0 slot: hbuf's frame NF is the fake frame FK, InflA_Lv7a's ia_lv7_fake):
   - tail_retA: the loop stopped with SRet rc (an arm jumps to the return block): lv_T7A_fake, a0 = rc;
   - tail_skipA: the loop left (SLeave) and the model's leave_need is false: lv_tailA's skip branch, then
     lv_T7A_fake, a0 = retvA; the memory is lv_tailA's (the leave's stores) before the return block's.
   The bounds lv_tailA asks are bundled as lv_bndA. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflMemS6a InflA_Lv6a InflA_Lv7a InflA_LvR0a InflA_LvR3a InflA_LvR4a InflA_LvR5a InflA_LvR6a InflA_LvR7a InflA_LvR8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section CallB.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** lv_tailA's bounds on the leave's state *)
  Definition lv_bndA (s : inflate_state) (c : icall) (r : iregs) : Prop :=
    0 <= ir_put r <= NO /\ 0 <= ir_next r <= NI /\ 0 <= ir_have r < 2 ^ 31 /\ 0 <= ir_left r <= ir_out r
    /\ ir_out r - ir_left r <= ir_put r /\ ir_out r < 2 ^ 31 /\ 0 <= ir_hold r < 2 ^ 64 /\ 0 <= ir_bits r < 64
    /\ 0 <= ic_total_in c < 2 ^ 64 /\ 0 <= ic_total_out c < 2 ^ 64 /\ 0 <= is_total s < 2 ^ 64
    /\ 0 <= is_wrap s < 8 /\ - 2 ^ 31 <= is_flags s < 2 ^ 31 /\ 0 <= is_check s < 2 ^ 64
    /\ - 2 ^ 31 <= is_last s < 2 ^ 31 /\ 0 <= is_mode s < 2 ^ 31
    /\ (forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c) i < 256)
    /\ ir_have r <= NI /\ - 2 ^ 31 <= ir_ret r < 2 ^ 31 /\ 0 <= is_wsize s < 2 ^ 31.

  (** the fake frame's facts the return block reads, at one memory *)
  Definition fkfA (M : word -> option byte) (flagp : Z) : Prop :=
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None)
    /\ cell s6a_segs M (NF + 56) 8 flagp /\ (forall x : word, bv_unsigned x = flagp -> M x <> None).
  Definition fkpA (RNG : footprint) (flagp : Z) : Prop :=
    0 <= flagp < 2 ^ 47 /\ (flagp + 1 <= sp - 640 \/ sp <= flagp) /\ (flagp + 1 <= NF \/ NF + 64 <= flagp)
    /\ amem_rng flagp 1 /\ rng RNG flagp 1.

  Lemma tail_retA : forall (RNG : footprint) (w0 : iw) (rc : Z) (w' : iw) (R2 : bvmap 5 word)
                           (M2 : word -> option byte) (flagp : Z),
    IAFP v RNG -> loop_postA v w0 (SRet rc) w' R2 M2 -> FK = NF -> sp < 2 ^ 47 -> fkfA M2 flagp -> fkpA RNG flagp ->
    exists R', mstepsF s6a_segs RNG (mkst R2 (zw pca_ret) M2 s6a_rom)
                 (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M2 NF (shadow_of NF) flagp) s6a_rom)
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw rc
      /\ (forall r o, In (r, o) ia_saved -> getr R' (Z_to_bv 5 r) = getr R0 (Z_to_bv 5 r))
      /\ getr R' 3 = getr R0 3 /\ getr R' 4 = getr R0 4.   (* r2: gp / tp kept *)
  Proof.
    intros RNG w0 rc w' R2 M2 flagp FP HLP HK Hsp (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl).
    (*                  , driver world,        (b) for J6A: the memory agrees with InflCallC.lfix's record (the padded
       record with the plain total_in on Z_NEED_DICT); the return block needs only the frame facts of whichever record
       it is *)
    destruct HLP as ((n0 & rt & HM) & _ & _ & HRt & _ & Hrc & _).
    remember (InflCallC.lfix (SRet rc) w') as wq eqn:Ewq. clear Ewq. destruct wq as [s c r].
    cbn [wset_r w_s w_c w_r] in HM.
    destruct HRt as (H8 & H9 & H20 & H23 & H27 & H3 & H4 & H10).
    destruct (lv_T7A_fake v RNG s c (irset_ret (irset_next r n0) rt) R2 M2 (rc mod 2 ^ 64) flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN
                AmL WF Rfl H8 H20 H23 H10 ltac:(rewrite zw_mod; exact H27) ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & B2 & B10 & Bsv & BF).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [rewrite B10, zw_mod; reflexivity|]. split; [exact Bsv|].
    split; [rewrite (BF 3%bv eq_refl); exact H3 | rewrite (BF 4%bv eq_refl); exact H4].
  Qed.

  Lemma tail_skipA : forall (RNG : footprint) (w0 : iw) (s : inflate_state) (c : icall) (r : iregs)
                            (R2 : bvmap 5 word) (M2 : word -> option byte) (flagp : Z),
    IAFP v RNG -> loop_postA v w0 SLeave (mkW s c r) R2 M2 -> FK = NF -> sp < 2 ^ 47 -> ck_tabs_shz0 M2 ->
    fkfA M2 flagp -> fkpA RNG flagp -> lv_bndA s c r -> needvA v s r = false ->
    exists R' M4 n0 rt,
      mstepsF s6a_segs RNG (mkst R2 (zw pca_leave) M2 s6a_rom)
        (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M4 NF (shadow_of NF) flagp) s6a_rom)
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw (retvA v r)
      /\ (forall q o, In (q, o) ia_saved -> getr R' (Z_to_bv 5 q) = getr R0 (Z_to_bv 5 q))
      /\ getr R' 3 = getr R0 3 /\ getr R' 4 = getr R0 4   (* r2: gp / tp kept *)
      /\ LMEMA v (mkW (Infl6C.sL (Infl6B.sR s r) (Infl6B.cR c r) r) (cLA v (Infl6B.sR s r) (Infl6B.cR c r) r)
                      (irset_ret (irset_next r n0) rt)) M4
      /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 /\ (forall x, M2 x <> None -> M4 x <> None).
  Proof.
    intros RNG w0 s c r R2 M2 flagp FP HLP HK Hsp TABS (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) B Hnv.
    destruct HLP as ((n0 & rt & HM) & _ & _ & HRL).
    cbn [wset_r w_s w_c w_r] in HM.
    pose proof HRL as (LF & LV & H27). cbn [w_r] in H27.
    destruct LF as (G2 & G8 & G9 & G18 & G25 & G23 & G20 & G7 & G22 & G29 & G3 & G4 & G10).
    destruct B as (Hput & Hnx & Hhv & Hlo & Hn & Hout & Hhd & Hbt & Htin & Htout & Htot & Hw & Hfl' & Hck & Hla & Hmd
                   & Hob & Hhv4 & Hret & Hws).
    destruct (lv_tailA v ADLER CRC RNG s c r n0 rt R2 M2 C FP HM HRL TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout
                Htot Hw Hfl' Hck Hla Hmd Hob Hhv4 Hret Hws)
      as (M4 & HM4 & AG4 & GR4 & _ & TS).
    destruct (TS Hnv) as (R5 & MS5 & D27 & D10 & Fr5).
    (* the fake frame's facts carried over the leave's stores *)
    pose proof (ia_am v C) as (Am_C & _ & Am_N & _).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3). pose proof (ia_d_NC v C) as DNC.
    pose proof (ia_d_sZ v C) as DSZ. pose proof (ia_d_sS v C) as DSS.
    assert (C56' : cell s6a_segs M4 (NF + 56) 8 flagp).
    { apply (cell_agree_out _ _ _ _ _ _ _ AG4); [| lia | unfold IA_NFR in CN2; lia | exact C56].
      intros y Hy Hin. unfold stk_out in Hin. cbn [app in_franges] in Hin. cbn in Hy.
      destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
      - unfold IA_NFR in DNC. lia.
      - exact (no_shadow_inS NF IA_NFR CS IA_CSTK y Am_N Am_C ltac:(unfold IA_CSTK; lia)
                 ltac:(unfold IA_NFR; lia) Hin).
      - destruct (DSZ y Hin) as (_ & _ & N). apply N. unfold IA_NFR. lia.
      - destruct (DSS y Hin) as (_ & _ & N). apply N. unfold IA_NFR. lia. }
    destruct (lv_T7A_fake v RNG _ _ _ R5 M4 (retvA v r mod 2 ^ 64) flagp C FP HM4 HK Hsp
                ltac:(intros x Hx; apply GR4, WNs, Hx) C56' Hfl DFS DFN AmL ltac:(intros x Hx; apply GR4, WF, Hx) Rfl
                (* zlib 1.4 (                 ): s8 = x24 (shadow of NF), s9 = x25 (NF) *)
                ltac:(rewrite (Fr5 8%bv eq_refl); exact G8) ltac:(rewrite (Fr5 24%bv eq_refl); exact G20)
                ltac:(rewrite (Fr5 25%bv eq_refl); exact G23) D10 ltac:(rewrite zw_mod; exact D27)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & B2 & B10 & Bsv & BF).
    exists R', M4, n0, rt. split; [eapply mstepsF_trans; [exact MS5 | exact MS]|].
    split; [exact B2|]. split; [rewrite B10, zw_mod; reflexivity|]. split; [exact Bsv|].
    split; [rewrite (BF 3%bv eq_refl), (Fr5 3%bv eq_refl); exact G3|].
    split; [rewrite (BF 4%bv eq_refl), (Fr5 4%bv eq_refl); exact G4|].
    split; [exact HM4|]. split; [exact AG4 | exact GR4].
  Qed.
End CallB.
End FXG.
