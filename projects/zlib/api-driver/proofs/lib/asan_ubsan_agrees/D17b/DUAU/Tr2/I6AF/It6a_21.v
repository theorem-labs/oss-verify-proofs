(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 8 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             It6a_21 re-walked onto the both image (ASan + UBSan).
   The both tail is + 0x450 .. + 0xcc0, assembled from the both pieces: blk_OFS (It6a_5), sort_phase (It6a_6: s9
   holds codes << 32 after it), blk_TS (It6a_7: the type switch's stores, no exit), blk_FS (It6a_7: the ENOUGH test at
   the root AFTER the stores, exit + 0xcc0 with a0 = 1, else the head + 0x74c), main_loop (It6a_17), blk_FE / blk_WB
   (It6a_18; the break state's scratch slot 64 is dropped between them). The registers of the both code: root a4, max
   a5, min a2, pb's shadow address a3. *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table's body after the over-subscription check (            +0x418 ..
   +0xab8): offs, sort, type switch, fill set-up, the main loop, the final entry and the write-back, against the model's
   tail of ItableModel.inflate_table_phases (work1 = itm_work .., ENOUGH at the root, it_loop, the final entry). The
   result's registers and memory as one predicate BPOST: a0 = the return value, ITMEM with the returned table, work,
   next and bits, and the registers the return path reads (s0, s2, s10, s11, sp). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItFpA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItableModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InftreesCoverage.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Rod6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import ItMemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF Require Import It6a_18.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac slia := Zify.zify; xlia zchecker.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Body.
Context {M0 : word -> option byte} {S lo codes pb F s1 spb cty : Z} {lens : arr}.
Variable B : itb M0 S lo codes pb F s1 lens.
Context {ty : codetype} {nx bits : Z} {tbl0 wk0 : arr}.
Hypothesis Hrod : rod6a_clear M0.
Hypothesis HrodW : forall x, ROD6a_LO <= x < ROD6a_HI -> ~ in_franges (ITW S pb F s1) x.
Hypothesis Hshlb : shz s6a_segs M0 LBASE_A 62.
Hypothesis Hshle : shz s6a_segs M0 LEXT_A 62.
Hypothesis Hshdb : shz0 s6a_segs M0 DBASE_A 64.
Hypothesis Hshde : shz0 s6a_segs M0 DEXT_A 64.
Hypothesis Hcty : cty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.cty6 ty.
Hypothesis Hnx : 0 <= nx /\ nx + InftreesCoverage.it_room ty <= 1444.
Hypothesis Hlw0 : arr_len wk0 = 288.
Hypothesis Hltb : arr_len tbl0 = 1444.
Hypothesis Hllens : arr_len lens = 320.
Local Notation IM := (ITMEM M0 S pb F s1 32768).
Local Notation IM65 := (ITMEM M0 S pb F s1 65536).
Local Notation KC := (KCb spb s1 pb S lo codes F cty).
Local Notation NXT := (S + 1384 + 4 * nx).
Local Notation CNT := (itm_count lens lo codes).
(* the footprint (I6AF/ItFpA): found by instance search at the call sites *)
Context {RNG : footprint} {FPI : itfp RNG S F s1}.

(** the body's result: a0, the memory with the returned arrays / next / bits, and the registers the return path reads *)
Definition BPOST (r : Z * arr * Z * Z * arr) (v8 v18 v26 v3 v4 : word) (R : bvmap 5 word) (m : word -> option byte) : Prop :=
  getr R 10 = zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r)
  /\ (exists cnt SV, IM65 m cnt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl r) (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r) SV /\ SVin SV)
  /\ getr R 8 = v8 /\ getr R 18 = v18 /\ getr R 26 = v26 /\ getr R 27 = zw F /\ getr R 2 = zw spb
  /\ getr R 3 = v3 /\ getr R 4 = v4.

Lemma IM_up : forall m cnt wk tb nxt bt SV, IM m cnt wk tb nxt bt SV -> IM65 m cnt wk tb nxt bt SV.
Proof.
  intros m cnt wk tb nxt bt SV H. destruct H as (AG & GR & Cw & Lw & Bw & Ct & Lt & Bt & Cc & Lc & Bc & Cn & Cb & Fs).
  unfold ITMEM. repeat (split; [assumption|]). split; [intros i Hi; specialize (Bc i Hi); slia|].
  repeat (split; [assumption|]). exact Fs.
Qed.

Local Ltac keepk Hfr H := match goal with |- getr ?R ?k = _ => rewrite (Hfr k) by reflexivity; exact H end.

(** + 0x450 -> + 0xcc0 (both): the model's tail once max <> 0 and the code set is not rejected *)
Lemma body_tail : forall regs m mx mn (PI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItSt -> Prop),
  let root := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_root bits mx mn in
  let work1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_work lens lo codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_offs CNT) wk0 in
  KC regs -> IM m CNT wk0 tbl0 NXT bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.I6AF.It6a_7.SV0 S F) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw root -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mx -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mn ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (pb / 2 ^ 3 + 2147450880) ->
  1 <= mx <= 15 -> 1 <= root <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.it_sort_ok lens lo codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_offs CNT) 288 = true ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) = false ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.it_loop_ok (Z.to_nat (codes + 1)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_ctx ty lens lo nx root mx) 288 320 1444
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_st0 mn nx root CNT tbl0 work1) = true) ->
  (forall st, PI st -> ty = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_sym st) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_match ty) ->
  (forall st st', PI st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_step (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_ctx ty lens lo nx root mx) st = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.ItCont st' -> PI st') ->
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) = false -> PI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_st0 mn nx root CNT tbl0 work1)) ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0x450)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_table + 0xcc0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ BPOST (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_not_enough ty (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_used root) then (1, tbl0, nx, bits, work1)
             else match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.it_loop (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_ctx ty lens lo nx root mx) codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ItableModel.itm_st0 mn nx root CNT tbl0 work1) with
                  | inr st => (1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st, nx, bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st)
                  | inl st =>
                      (0, (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st =? 0)
                           then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_next st + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_huff st) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_pack 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_len st - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_drop st) 0)
                           else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_tbl st), nx + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_used st, root, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.t_work st)
                  end)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4) R m'.
Proof.
  fpi_facts FPI.
  intros regs m mx mn PI root work1 HK HM H14 H15 H12 H13 Hmx Hroot Hsort Hloop PIw PIs PI0.
  assert (HSV0 : SVin (SV0 S F)) by (apply SVin_b; reflexivity).
  pose proof HK as HK'. destruct HK' as (K2 & K9 & K19 & K20 & K21 & K22 & K23 & K24 & K25 & K27).
  destruct (blk_OFS B m CNT wk0 tbl0 NXT bits (SV0 S F) regs HK HM HSV0)
    as (R1 & m1 & Hms1 & HK1 & A16 & HM1 & HO1 & Hfr1).
  destruct (sort_phase B m1 CNT wk0 tbl0 NXT bits (SV0 S F) R1 HK1 A16 HM1 HO1 HSV0 Hlw0 Hsort)
    as (R2 & m2 & Hms2 & HK2 & HM2 & Hfr2).
  fold work1 in HM2.
  assert (Hk2 : forall k, reg_in k [5; 6; 7; 10; 11; 16; 17; 25; 28; 29; 30; 31]%bv = false -> getr R2 k = getr regs k).
  { intros k Hk. rewrite (Hfr2 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)).
    apply Hfr1. eapply reg_in_sub; [| exact Hk]. reflexivity. }
  destruct (blk_TS B ty m2 CNT work1 tbl0 NXT bits R2 Hcty HK2 HM2) as (R3 & m3 & Hms3 & HK3 & HM3 & Hfr3).
  assert (Hk3 : forall k, reg_in k [5; 6; 7; 10; 11; 16; 17; 25; 28; 29; 30; 31]%bv = false -> getr R3 k = getr regs k).
  { intros k Hk. rewrite (Hfr3 k ltac:(eapply reg_in_sub; [| exact Hk]; reflexivity)). apply Hk2. exact Hk. }
  assert (Hnx' : 0 <= nx < 1444) by (unfold InftreesCoverage.it_room in Hnx; destruct ty;
                                     unfold ENOUGH_LENS, ENOUGH_DISTS in Hnx; slia).
  destruct (blk_FS B ty root mx mn nx m3 CNT work1 tbl0 bits R3 Hcty HK3 ltac:(keepk Hk3 H14) ltac:(keepk Hk3 H15)
              ltac:(keepk Hk3 H12) Hroot ltac:(keepk Hk3 H13) HM3 Hnx')
    as (R4 & m4 & Hms4 & Hfail & Hok & Hfr4).
  destruct (it_not_enough ty (itm_used root)) eqn:Ene.
  - (* ENOUGH at the root: 1 *)
    rewrite ?Ene in Hms4, Hfail. destruct (Hfail eq_refl) as (HK4 & A10 & HM4).
    exists R4, m4. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
    split; [exact A10|].
    split; [exists CNT, (SV0 S F); split; [apply IM_up; exact HM4 | exact HSV0]|].
    split; [rewrite (Hfr4 8%bv), (Hk3 8%bv) by reflexivity; reflexivity|].
    split; [rewrite (Hfr4 18%bv), (Hk3 18%bv) by reflexivity; reflexivity|].
    split; [rewrite (Hfr4 26%bv), (Hk3 26%bv) by reflexivity; reflexivity|].
    split; [rewrite (Hfr4 27%bv) by reflexivity; keepk Hk3 K27|].
    split; [rewrite (Hfr4 2%bv) by reflexivity; keepk Hk3 K2|].
    split; [rewrite (Hfr4 3%bv), (Hk3 3%bv) by reflexivity; reflexivity
           | rewrite (Hfr4 4%bv), (Hk3 4%bv) by reflexivity; reflexivity].
  - (* the loop *)
    rewrite ?Ene in Hms4, Hok, Hloop. specialize (Hok eq_refl). specialize (Hloop eq_refl). specialize (PI0 eq_refl).
    destruct Hok as (HK4 & HS4 & HM4). rewrite Hcty in HK4.
    destruct (main_loop B Hrod HrodW Hshlb Hshle Hshdb Hshde Hroot Hmx Hnx' PI PIw PIs (Z.to_nat (codes + 1))
                (itm_st0 mn nx root CNT tbl0 work1) R4 m4
                ltac:(unfold LI, itm_st0; cbn [t_count t_work t_tbl t_used t_low t_curr t_drop t_next t_sym];
                      split; [exact HK4|]; split; [exact HS4|]; split; [apply IM_up; exact HM4|];
                      split; [left; reflexivity|]; split; [left; reflexivity | slia]) PI0 Hloop) as (R5 & m5 & HR5).
    rewrite it_loop_is_n.
    assert (Hc : 0 <= codes) by (pose proof (ib_lo _ _ _ _ _ _ _ _ B); slia).
    rewrite Z2Nat.id in HR5 by slia.
    destruct (it_loop_n (itm_ctx ty lens lo nx root mx) (codes + 1) (itm_st0 mn nx root CNT tbl0 work1)) as [st|st].
    + (* the loop's end: the final entry, the write-back, 0 *)
      destruct HR5 as (Hms5 & (HK5 & HS5 & HM5 & Hnn & Hd & Hl & Hh & Hu) & Hfit).
      destruct (blk_FE B st R5 m5 HK5 HS5 HM5 Hd Hl Hh ltac:(slia) Hfit Hu) as (R6 & m6 & Hms6 & HM6 & Hfr6).
      pose proof HK5 as HK5'.
      destruct HK5' as (L2 & L9 & L19 & L20 & L21 & L22 & L23 & L24 & L27 & L14 & L15 & L13 & L8 & L18 & L26 & L3 & L4).
      (* the trip's scratch slot 64 leaves the list *)
      eassert (HM6' : IM65 m6 _ _ _ NXT bits (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st))).
      { eapply ITM_incl; [exact HM6 | apply incl_tl; apply incl_refl]. }
      destruct (blk_WB B R6 m6 _ _ _ (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st)
                  ltac:(keepk Hfr6 L9) ltac:(keepk Hfr6 L19) ltac:(keepk Hfr6 L20) ltac:(keepk Hfr6 L14)
                  ltac:(keepk Hfr6 L13) HM6' Hu Hroot Hnx')
        as (R7 & m7 & Hms7 & HM7 & A10 & Hfr7).
      exists R7, m7. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
      unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
      split; [exact A10|].
      split; [exists (t_count st), (SVM S F root ty (t_used st) (lowv (t_low st)) (t_curr st) (t_sym st));
              split; [exact HM7 | apply SVin_b; reflexivity]|].
      split; [rewrite (Hfr7 8%bv), (Hfr6 8%bv) by reflexivity; rewrite L8; rewrite (Hk3 8%bv) by reflexivity; reflexivity|].
      split; [rewrite (Hfr7 18%bv), (Hfr6 18%bv) by reflexivity; rewrite L18; rewrite (Hk3 18%bv) by reflexivity; reflexivity|].
      split; [rewrite (Hfr7 26%bv), (Hfr6 26%bv) by reflexivity; rewrite L26; rewrite (Hk3 26%bv) by reflexivity; reflexivity|].
      split; [rewrite (Hfr7 27%bv), (Hfr6 27%bv) by reflexivity; exact L27|].
      split; [rewrite (Hfr7 2%bv), (Hfr6 2%bv) by reflexivity; exact L2|].
      split; [rewrite (Hfr7 3%bv), (Hfr6 3%bv) by reflexivity; rewrite L3; rewrite (Hk3 3%bv) by reflexivity; reflexivity|].
      rewrite (Hfr7 4%bv), (Hfr6 4%bv) by reflexivity; rewrite L4; rewrite (Hk3 4%bv) by reflexivity; reflexivity.
    + (* ENOUGH inside the loop: 1 *)
      destruct HR5 as (Hms5 & (HK5 & A10 & (SV & HM5 & HSV))).
      pose proof HK5 as HK5'.
      destruct HK5' as (L2 & L9 & L19 & L20 & L21 & L22 & L23 & L24 & L27 & L14 & L15 & L13 & L8 & L18 & L26 & L3 & L4).
      exists R5, m5. split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
      unfold BPOST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work; cbn [fst snd].
      split; [exact A10|]. split; [exists (t_count st), SV; split; [exact HM5 | exact HSV]|].
      split; [rewrite L8, (Hk3 8%bv) by reflexivity; reflexivity|].
      split; [rewrite L18, (Hk3 18%bv) by reflexivity; reflexivity|].
      split; [rewrite L26, (Hk3 26%bv) by reflexivity; reflexivity|]. split; [exact L27|]. split; [exact L2|].
      split; [rewrite L3, (Hk3 3%bv) by reflexivity; reflexivity | rewrite L4, (Hk3 4%bv) by reflexivity; reflexivity].
Qed.
End Body.
End FXG.
