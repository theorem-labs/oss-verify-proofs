(*         (ZD2_P, deflateSetDictionary,           ): part D on the dsl plain image, the final stores
   (deflateSetDictionary + 0x250 .. + 0x294, then `j` to the epilogue at + 0x48, a3 = Z_OK) and the whole E1 body
   + 0x1ac .. + 0x48 (the P twin of                 lookahead in a0, the return value in a3):
     strm->next_in = next; strm->avail_in = avail; s->strstart += s->lookahead; s->block_start = (long)s->strstart;
     s->insert = s->lookahead; s->lookahead = 0; s->match_length = s->prev_length = MIN_MATCH-1;
     s->match_available = 0; s->wrap = wrap; return Z_OK;
   The state's fields as dsl_scalars of sdf (the model's tail without the stream), the two z_stream cursors as cells,
   everything else of the memory unchanged since the first fill_window call outside LF and the stores. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap SetDict6pA SetDict6pB SetDict6pC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(** the model's tail after the loops (Deflate.deflateSetDictionary_m), the stream aside *)
Definition sdf (s : deflate_state) (wrap : Z) : deflate_state :=
  let s := set_strstart s (ds_strstart s + ds_lookahead s) in
  let s := set_block_start s (ds_strstart s) in
  let s := set_insert s (ds_lookahead s) in
  let s := set_lookahead s 0 in
  let s := set_prev_length s (MIN_MATCH - 1) in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_match_available s 0 in
  set_wrap s wrap.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SDD.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6p ROM.
Hypothesis MEMCPY : memcpy_run6p.
Hypothesis MEMSET : memset_run6p.
Hypothesis ADLER : adler32_run6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6Ap.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6P_LO <= x < IMG6P_HI -> False.
Hypothesis HSimg : S + dsl_SIZE <= IMG6P_LO \/ IMG6P_HI <= S.
Local Abbreviation SRI := (SetDict6pA.SRI mem S sp p zp ds ROM).

Lemma in_or_app_fr : forall (F G : franges) x, in_franges F x \/ in_franges G x -> in_franges (F ++ G) x.
Proof using .
  induction F as [|[lo len] F IH]; intros G x H; cbn [app in_franges] in *; [destruct H as [[]|H]; exact H|].
  destruct H as [[H|H]|H]; [left; exact H | right; apply IH; left; exact H | right; apply IH; right; exact H].
Qed.
Local Abbreviation SC := (SetDict6pA.SC ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(** the final stores' configuration: stop at the epilogue (+ 0x48) *)
Definition sdD : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrP.f_deflateSetDictionary + 0x4c))] [].

Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6pB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs sdD fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(** the stores' write set beyond LF: wrap, match_length .. match_available, prev_length *)
Definition FST : franges := [(S + 48, 4); (S + 160, 12); (S + 184, 4)].

Definition fin_clob : list reg := [10; 11; 12; 13; 14]%bv.

(* zlib 1.4's image: s5 = strm (was s4), s4 = &s->insert (S + 5932; the insert store is `sw a0,0(s4)` and comes
   first), s2 = the saved next_in, s1 = the saved avail_in, s3 = wrap *)
Lemma sd_final : forall regs m s (ni ai wr : Z),
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw (ds_lookahead s) -> getr regs 21 = zw strm ->
  getr regs 20 = zw (S + 5932) ->
  getr regs 18 = zw ni -> getr regs 9 = zw ai -> getr regs 19 = zw wr ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 64 -> 0 <= wr < 2 ^ 64 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x1fc)) : word) m s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x4c)) : word) m' s6p_rom)
    /\ dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc m' S p (sdf s wr)
    /\ dsl_windowA DPImg.psegs m' p s /\ dsl_prevA DPImg.psegs m' p s /\ dsl_headA DPImg.psegs m' p s
    /\ zsl_scalars DPImg.psegs m' strm zp S (cset_avail_in (cset_next_in (ds_strm s) (ni - INP)) ai)
    /\ agree_out (LFW ++ FST) mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'
    /\ getr R 13 = zw 0
    /\ (forall r : reg, reg_in r fin_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HSimg PV2 ROM_local.
  intros regs m s ni ai wr HRI HK HW O8 O2 O10 O21 O20 O18 O9 O19 Hni Hai Hwr.
  pose proof HRI as (Hz & Hag & Hgr & Hrom). open_fw. open_wf HW.
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MZ : mapped m strm zsl_SIZE) by (intros x Hx; apply Hgr, MZ0, Hx).
  clear MS0 MZ0.
  cellS Hz dsl_strstart C172.
  pose proof Hz as (Hsc & Hwin & Hprev & Hhead & Hzs & _).
  apart 1%nat 5%nat.
  run SP0 30%nat (@nil bool) [RVal (EVar 41)]
      [(10, EVar 42); (21, EVar 37); (18, EVar 43); (9, EVar 44); (19, EVar 45); (20, EAdd (EVar 32) (ELit 5932))]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)]
      [ds_strstart s; ds_lookahead s; ni; ai; wr]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  eexists R, _. split; [exact Hms|].
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 2%nat 5%nat. apart 3%nat 5%nat. apart 4%nat 5%nat.
  lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) =>
    assert (AgS : agree_out [(S, dsl_SIZE); (strm, 12)] m M)
      by (repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                    first [apply sub_franges_here; unfold dsl_SIZE; lia
                          | apply sub_franges_later; apply sub_franges_here; lia]]);
          apply agree_out_refl);
    assert (AgF : agree_out (LFW ++ FST) m M)
      by (repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                    unfold FillWin6Ap.LF, FST; cbn [app];
                    repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
          apply agree_out_refl)
  end.
  split.
  { replace (sdf s wr) with (set_wrap (set_strstart (set_match_available (set_match_length (set_block_start
              (set_prev_length (set_lookahead (set_insert s (ds_lookahead s)) 0) 2) (ds_strstart s + ds_lookahead s)) 2) 0)
              (ds_strstart s + ds_lookahead s)) wr) by reflexivity.
    apply dsl_upd_wrap; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_strstart; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_match_available; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_match_length; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_block_start; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_prev_length; [| lia | unfold dsl_SIZE; lia].
    apply dsl_upd_lookahead; [| lia | unfold dsl_SIZE; lia].
    (* the two stream stores, then (innermost, the first store of 1.4's tail) insert *)
    assert (UI : forall mm,
               dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc mm S p s ->
               dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                 (wbytes mm (zw (S + 5932)) (Z_to_le_bytes 4 (ds_lookahead s))) S p (set_insert s (ds_lookahead s)))
      by (intros mm H; apply dsl_upd_insert; [exact H | lia | unfold dsl_SIZE; lia]).
    pose proof (UI _ Hsc) as HI. clear UI.
    unfold dsl_scalars in *.
    apply fields_write_other with (size := dsl_SIZE); [| exact dsl_layout_within | lia | unfold dsl_SIZE; lia | lia
                               | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; unfold dsl_SIZE; lia].
    apply fields_write_other with (size := dsl_SIZE); [exact HI | exact dsl_layout_within | lia | unfold dsl_SIZE; lia | lia
                               | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; unfold dsl_SIZE; lia]. }
  split.
  { unfold dsl_windowA in *. rewrite Kwl in *.
    eapply cells_agree_out; [exact AgS | | lia | lia | lia | exact Hwin].
    apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_cons; [lia | apply disj_franges_nil]]. }
  split.
  { unfold dsl_prevA in *. rewrite Kpl in *.
    eapply cells_agree_out; [exact AgS | | lia | lia | lia | exact Hprev].
    apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_cons; [lia | apply disj_franges_nil]]. }
  split.
  { unfold dsl_headA in *. rewrite Khl in *.
    eapply cells_agree_out; [exact AgS | | lia | lia | lia | exact Hhead].
    apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_cons; [lia | apply disj_franges_nil]]. }
  split.
  { repeat (apply zsl_scalars_frame; [| lia | unfold zsl_SIZE; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn; unfold zsl_SIZE; lia]).
    apply zsl_upd_avail_in; [| lia | unfold zsl_SIZE; lia].
    replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
    replace (Z_to_le_bytes 8 ni) with (Z_to_le_bytes 8 (INP + (ni - INP))) by (f_equal; lia).
    apply zsl_upd_next_in; [| lia | unfold zsl_SIZE; lia].
    apply zsl_scalars_frame; [exact Hzs | lia | unfold zsl_SIZE; lia | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                             | rewrite ?length_Z_to_le_bytes; cbn; unfold zsl_SIZE; lia]. }
  split.
  { eapply agree_out_trans; [| exact AgF].
    eapply agree_out_weaken; [exact Hag|]. intros x Hx. apply in_or_app_fr. left. exact Hx. }
  split; [intros x Hx; repeat apply wbytes_grows; apply Hgr; exact Hx|].
  split.
  { apply (proj1 ROM_local m); [exact Hrom|]. intros x Hx. apply AgS. cbn [in_franges]. intros [H|[H|[]]].
    - destruct HSimg as [HS|HS]; unfold dsl_SIZE in *; lia.
    - apply (HLFimg (bv_unsigned x)); [| exact Hx]. unfold FillWin6Ap.LF. cbn [in_franges]. do 9 right. left. lia. }
  symex_reg HR (13%bv : reg) as A13. split; [exact A13 | fr_weak Hfr].
Qed.

Definition body_clob : list reg := 1%bv :: 22%bv :: c_clob.

(** the E1 body: deflateSetDictionary + 0x158 (jal fill_window, a0 = s0 = s) .. the epilogue (+ 0x4c), a3 = Z_OK
    (zlib 1.4's offsets and registers: s5 = strm, s4 = &s->insert, s6 = 2) *)
Theorem sd_body : forall regs (ni ai wr : Z),
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S -> getr regs 21 = zw strm ->
  getr regs 20 = zw (S + 5932) ->
  getr regs 18 = zw ni -> getr regs 9 = zw ai -> getr regs 19 = zw wr ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 64 -> 0 <= wr < 2 ^ 64 ->
  ds_lookahead ds = 0 -> 0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x158)) : word) mem s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x4c)) : word) m' s6p_rom)
    /\ dsl_scalars DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc m' S p
         (sdf (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) wr)
    /\ dsl_windowA DPImg.psegs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ dsl_prevA DPImg.psegs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ dsl_headA DPImg.psegs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ zsl_scalars DPImg.psegs m' strm zp S
         (cset_avail_in (cset_next_in (ds_strm (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
                                      (ni - INP)) ai)
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ agree_out (LFW ++ FST) mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'
    /\ getr R 13 = zw 0
    /\ (forall r : reg, reg_in r body_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HLFimg HROM HSimg Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs ni ai wr O8 O2 O10 O21 O20 O18 O9 O19 Hni Hai Hwr L0 Hhw0.
  destruct (SetDict6pC.sd_loops mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 HROM ROM_local MEMCPY MEMSET ADLER
              HLFimg regs O8 O2 O10 L0 Hhw0)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HW1 & Hhw1 & L1 & A13 & Hfr1).
  set (Y := setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) in *.
  destruct (sd_final R1 m1 Y ni ai wr HRI1 HK1 HW1
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 2%bv eq_refl); exact O2) A13
              ltac:(rewrite (Hfr1 21%bv eq_refl); exact O21) ltac:(rewrite (Hfr1 20%bv eq_refl); exact O20)
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact O18)
              ltac:(rewrite (Hfr1 9%bv eq_refl); exact O9) ltac:(rewrite (Hfr1 19%bv eq_refl); exact O19) Hni Hai Hwr)
    as (R2 & m2 & Hms2 & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & Hfr2).
  exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [exact D4|]. split; [exact D5|].
  split; [exact HK1|]. split; [exact HW1|]. split; [exact Hhw1|]. split; [exact L1|]. split; [exact D6|]. split; [exact D7|].
  split; [exact D8|]. split; [exact D9|].
  intros r Hr. rewrite (Hfr2 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
  exact (Hfr1 r ltac:(eapply reg_in_sub; [| exact Hr]; reflexivity)).
Qed.

End SDD.
End FXG.
