(*         (ZD2_U, deflateSetDictionary,           ): part D, the final stores (deflateSetDictionary + 0x2c4 ..
   + 0x30c, then `j` to the epilogue at + 0x60) and the whole E1 body + 0x1c8 .. + 0x60:
     strm->next_in = next; strm->avail_in = avail; s->strstart += s->lookahead; s->block_start = (long)s->strstart;
     s->insert = s->lookahead; s->lookahead = 0; s->match_length = s->prev_length = MIN_MATCH-1;
     s->match_available = 0; s->wrap = wrap; return Z_OK;
   The state's fields as dsl_scalars of sdf (the model's tail without the stream), the two z_stream cursors as cells,
   everything else of the memory unchanged since the first fill_window call outside LF and the stores. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import SetDict6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uN. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import SetDict6uC.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Local Ltac hide_disj := repeat match goal with H : ?A \/ ?B |- _ => change (@id Prop (A \/ B)) in H end.   (*     step 2 (        ),               *)
Local Ltac unhide_disj := repeat match goal with H : @id Prop ?A |- _ => change A in H end.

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
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis Hwrap0 : ds_wrap ds = 0.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis HUB : ub_pre S p zp.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.
Hypothesis HSimg : S + dsl_SIZE <= IMG6U_LO \/ IMG6U_HI <= S.
Local Abbreviation SRI := (SetDict6uA.SRI mem S sp p zp ds ROM).

Lemma in_or_app_fr : forall (F G : franges) x, in_franges F x \/ in_franges G x -> in_franges (F ++ G) x.
Proof using .
  induction F as [|[lo len] F IH]; intros G x H; cbn [app in_franges] in *; [destruct H as [[]|H]; exact H|].
  destruct H as [[H|H]|H]; [left; exact H | right; apply IH; left; exact H | right; apply IH; right; exact H].
Qed.
Local Abbreviation SC := (SetDict6uA.SC ds).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(** the final stores' configuration: stop at the epilogue (+ 0x60) *)
Definition sdD : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrU.f_deflateSetDictionary + 0x64)); (addr! (AddrU.f_deflateSetDictionary + 0x32c))] [].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := fail.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs sdD fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open base fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (SetDict6uB.SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs sdD fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(** the stores' write set beyond LF: wrap, match_length .. match_available, prev_length *)
Definition FST : franges := [(S + 48, 4); (S + 160, 12); (S + 184, 4)].

Definition fin_clob : list reg := [10; 11; 12; 13]%bv.

(* zlib 1.4's image: s5 = the saved next_in, s2 = the saved avail_in, s1 = &s->insert (S + 5932; the insert store is
   `sw a3,0(s1)` and comes first), s3 = wrap, s4 = strm; the epilogue is at + 0x64 *)
Lemma sd_final : forall regs m s (ni ai wr : Z),
  SRI m s -> SC s -> fw_wf ws hs s ->
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 13 = zw (ds_lookahead s) -> getr regs 20 = zw strm ->
  getr regs 21 = zw ni -> getr regs 18 = zw ai -> getr regs 9 = zw (S + 5932) -> getr regs 19 = zw wr ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 64 -> 0 <= wr < 2 ^ 64 ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x2e8)) : word) m s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x64)) : word) m' s6u_rom)
    /\ dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p (sdf s wr)
    /\ dsl_windowA s6u_segs m' p s /\ dsl_prevA s6u_segs m' p s /\ dsl_headA s6u_segs m' p s
    /\ zsl_scalars s6u_segs m' strm zp S (cset_avail_in (cset_next_in (ds_strm s) (ni - INP)) ai)
    /\ agree_out (LFW ++ FST) mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'
    /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r fin_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HSimg HUB PV2 ROM_local.
  intros regs m s ni ai wr HRI HK HW O8 O2 O13 O20 O21 O18 O9 O19 Hni Hai Hwr.
  pose proof HRI as (Hz & Hag & Hgr & Hrom). open_fw. open_ub HUB. open_wf HW.
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MZ : mapped m strm zsl_SIZE) by (intros x Hx; apply Hgr, MZ0, Hx).
  clear MS0 MZ0.
  cellS Hz dsl_strstart C172.
  pose proof Hz as (Hsc & Hwin & Hprev & Hhead & Hzs & _).
  apart 1%nat 5%nat.
  run_open SP0 30%nat (@nil bool) [RVal (EVar 41)]
      [(13, EVar 42); (20, EVar 37); (21, EVar 43); (18, EVar 44); (19, EVar 45); (9, EAdd (EVar 32) (ELit 5932))]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)]
      [ds_strstart s; ds_lookahead s; ni; ai; wr]
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))). 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  eexists R, _. split; [exact Hms|].
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  apart 1%nat 2%nat. apart 1%nat 3%nat. apart 1%nat 4%nat. apart 2%nat 5%nat. apart 3%nat 5%nat. apart 4%nat 5%nat.
  hide_disj. lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) =>
    assert (AgS : agree_out [(S, dsl_SIZE); (strm, 12)] m M)
      by (repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                    first [apply sub_franges_here; unfold dsl_SIZE; lia
                          | apply sub_franges_later; apply sub_franges_here; lia]]);
          apply agree_out_refl)
  end.
  lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) =>
    assert (AgF : agree_out (LFW ++ FST) m M)
      by (repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                    unfold FillWin6uA.LF, FST; cbn [app];
                    repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
          apply agree_out_refl)
  end. all: unhide_disj.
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
               dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc mm S p s ->
               dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc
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
    - clear - HSimg Hx H; destruct HSimg as [HS|HS]; unfold dsl_SIZE in *; lia.
    - apply (HLFimg (bv_unsigned x)); [| exact Hx]. unfold FillWin6uA.LF. cbn [in_franges]. do 9 right. left. lia. }
  symex_reg HR (10%bv : reg) as A10. split; [exact A10 | fr_weak Hfr].
Qed.

Definition body_clob : list reg := 1%bv :: 22%bv :: 23%bv :: c_clob.

(** the E1 body: deflateSetDictionary + 0x1ec (jal fill_window, a0 = s0 = s) .. the epilogue (+ 0x64), a0 = Z_OK
    (zlib 1.4's offsets and registers: s5 = next_in, s2 = avail_in, s1 = &s->insert) *)
Theorem sd_body : forall regs (ni ai wr : Z),
  getr regs 8 = zw S -> getr regs 2 = zw sp -> getr regs 10 = zw S -> getr regs 20 = zw strm ->
  getr regs 21 = zw ni -> getr regs 18 = zw ai -> getr regs 9 = zw (S + 5932) -> getr regs 19 = zw wr ->
  0 <= ni < 2 ^ 64 -> 0 <= ai < 2 ^ 64 -> 0 <= wr < 2 ^ 64 ->
  ds_lookahead ds = 0 -> BSI ds -> ds_strstart ds - ds_block_start ds + cs_avail_in (ds_strm ds) <= 2 ^ 62 ->
  0 <= ds_high_water ds <= 2 * ws ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x1ec)) : word) mem s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x64)) : word) m' s6u_rom)
    /\ dsl_scalars s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc m' S p
         (sdf (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) wr)
    /\ dsl_windowA s6u_segs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ dsl_prevA s6u_segs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ dsl_headA s6u_segs m' p (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ zsl_scalars s6u_segs m' strm zp S
         (cset_avail_in (cset_next_in (ds_strm (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)))
                                      (ni - INP)) ai)
    /\ SC (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ fw_wf ws hs (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds))
    /\ 0 <= ds_high_water (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) <= 2 * ws
    /\ ds_lookahead (setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) < 3
    /\ agree_out (LFW ++ FST) mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'
    /\ getr R 10 = zw 0
    /\ (forall r : reg, reg_in r body_clob = false -> getr R r = getr regs r).
Proof using ADLER HD2 HFW HINP HLFimg HROM HSimg HUB Hwrap0 MEMCPY MEMSET PV2 ROM_local.
  intros regs ni ai wr O8 O2 O10 O20 O21 O18 O9 O19 Hni Hai Hwr L0 HB0 Hq0 Hhw0.
  destruct (SetDict6uC.sd_loops mem S sp p zp ds ROM HFW Hwrap0 HD2 PV2 HROM ROM_local MEMCPY MEMSET ADLER HUB HINP
              HLFimg regs O8 O2 O10 L0 HB0 Hq0 Hhw0)
    as (R1 & m1 & Hms1 & HRI1 & HK1 & HW1 & Hhw1 & L1 & A13 & Hfr1).
  set (Y := setdict_outer (Z.to_nat (cs_avail_in (ds_strm ds) + 2)) (fill_window ds)) in *.
  destruct (sd_final R1 m1 Y ni ai wr HRI1 HK1 HW1
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact O8) ltac:(rewrite (Hfr1 2%bv eq_refl); exact O2) A13
              ltac:(rewrite (Hfr1 20%bv eq_refl); exact O20) ltac:(rewrite (Hfr1 21%bv eq_refl); exact O21)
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
