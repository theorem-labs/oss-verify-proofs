(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* s5 (                ), seat of the Both/ layer,             the BOTH image's twin of                   (template md5
   6653587a), a MIDDLE text (no machine step of its own: it chains seat A2's lv_T7A_fake and lv_tailA). DRAFT.
   The Require lines were pointed at the Both texts by                             WHAT CHANGES AGAINST THE TEMPLATE:
   - fkpA: the flag byte lies apart from inflate()'s save area [sp - 672, sp) (the template: 640), as the both
     lv_T7A_fake takes it (the both prologue is `add sp,sp,-672`; Both.J6A.InflCtx6a.IA_SAVE);
   - tail_retA: its text is the template's: the both LREGA_ret has the template's eight conjuncts in the template's
     order (sp, FA, the shadow of NF, NF, rc, gp, tp, FK), in other registers (x27 NF, x26 rc, x1 FK), and the proof
     takes them by position;
   - tail_skipA: the both loop_postA at SLeave carries NO stale next: `exists rt` where the template had
     `exists n0 rt`, so the statement's witness list and its LMEMA lose n0; the both LFIXLA has ten conjuncts (x2 CSP,
     x8 sp, x9 FA, x18 ZP, x21 SHB, x27 NF, x24 the shadow of NF, x3, x4, x1 FK) where the template had thirteen; NF
     is kept in x27 (the template: x25).
   The template's header follows. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR8a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
    0 <= flagp < 2 ^ 47 /\ (flagp + 1 <= sp - 672 \/ sp <= flagp) /\ (flagp + 1 <= NF \/ NF + 64 <= flagp)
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

  Lemma tail_skipA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                            (R2 : bvmap 5 word) (M2 : word -> option byte) (flagp : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v w0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R2 M2 -> FK = NF -> sp < 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2 ->
    fkfA M2 flagp -> fkpA RNG flagp -> lv_bndA s c r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR3a.needvA v s r = false ->
    (* THE BOTH IMAGE (s5): no stale next: the witnesses are R', M4 and rt (the template: R' M4 n0 rt), and the
       leave's record is `irset_ret r rt` (the template: `irset_ret (irset_next r n0) rt`), as the both loop_postA
       gives it at SLeave *)
    exists R' M4 rt,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF M4 NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR4a.retvA v r)
      /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 q))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4   (* r2: gp / tp kept *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR6a.cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rt)) M4
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 /\ (forall x, M2 x <> None -> M4 x <> None).
  Proof.
    intros RNG w0 s c r R2 M2 flagp FP HLP HK Hsp TABS (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) B Hnv.
    destruct HLP as ((rt & HM) & _ & _ & HRL).
    cbn [wset_r w_s w_c w_r] in HM.
    pose proof HRL as (LF & LV & H26). cbn [w_r] in H26.
    (* the both LFIXLA: x2 CSP, x8 sp, x9 FA, x18 ZP, x21 SHB, x27 NF, x24 the shadow of NF, x3, x4, x1 FK *)
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G27 & G24 & G3 & G4 & G1).
    destruct B as (Hput & Hnx & Hhv & Hlo & Hn & Hout & Hhd & Hbt & Htin & Htout & Htot & Hw & Hfl' & Hck & Hla & Hmd
                   & Hob & Hhv4 & Hret & Hws).
    (* DRAFT: lv_tailA's both head is seat A2's (InflA_LvR7a, not stated yet at       ): taken here as the template's
       without the stale next n0; TS's skip branch gives the return code's register (D26: x26), the fake frame's (D1:
       x1) and the frame of the other registers, in the template's order *)
    destruct (lv_tailA v ADLER CRC RNG s c r rt R2 M2 C FP HM HRL TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout
                Htot Hw Hfl' Hck Hla Hmd Hob Hhv4 Hret Hws)
      as (M4 & HM4 & AG4 & GR4 & _ & TS).
    destruct (TS Hnv) as (R5 & MS5 & D26 & D1 & Fr5).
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
                (* the both image: s8 = x24 (the shadow of NF), s11 = x27 (NF); the template: x24, x25 *)
                ltac:(rewrite (Fr5 8%bv eq_refl); exact G8) ltac:(rewrite (Fr5 24%bv eq_refl); exact G24)
                ltac:(rewrite (Fr5 27%bv eq_refl); exact G27) D1 ltac:(rewrite zw_mod; exact D26)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & B2 & B10 & Bsv & BF).
    exists R', M4, rt. split; [eapply mstepsF_trans; [exact MS5 | exact MS]|].
    split; [exact B2|]. split; [rewrite B10, zw_mod; reflexivity|]. split; [exact Bsv|].
    split; [rewrite (BF 3%bv eq_refl), (Fr5 3%bv eq_refl); exact G3|].
    split; [rewrite (BF 4%bv eq_refl), (Fr5 4%bv eq_refl); exact G4|].
    split; [exact HM4|]. split; [exact AG4 | exact GR4].
  Qed.
End CallB.
End FXG.
