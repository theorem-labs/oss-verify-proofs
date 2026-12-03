(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aF.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aF. *)
(*                            's D6A/FillWinF6aF replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, the end: high_water (f + 0x8ec: zero
   the window past the data, WIN_INIT bytes or up to its end, by at most one __asan_memset call; the twin of
   FillWin6uD.exit_run with its xfin / xmem pieces) and the epilogue (f + 0x9e4; the twin of FillWin6uD.epi_run). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMSET : asan_memset_run6aFk.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).
Local Abbreviation RI_updW := (FillWin6aA.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_high_water :=
  (FillWin6aA.RI_high_water mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation win_tight := (FillWinF6aR.win_tight mem S sp p zp ds HFW HD2 PV2 HAM).
Local Abbreviation RI_callee := (FillWinF6aR.RI_callee mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HAM HLFimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold mapped, FW_STK, dsl_SIZE, zsl_SIZE in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold FillWin6aA.fl_list1, FillWin6aA.fl_list2 in Hfl1, Hfl2; cbn [FillWin6aA.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
Local Ltac div_lia :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
  Z.div_mod_to_equations; lia.

(* a side goal of a walk, without fwa_lia's per-disjunction retries *)
Local Ltac hw_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia ].

(** * __asan_memset(window + off, 0, n): the window zeroed in [off, off + n) *)

(*                   (proof only): the runs' two costly hook goal shapes (      z73): the state's shadow bytes are
   accessible (proved once, by fwf_hook itself, for any offset) and read 0 (the shz0 fact that starts at S tried
   first); every other hook goal goes to the file's own hooks *)
Lemma shAccS : forall c, 0 <= c < 5968 -> acc_in RNG (zw ((S + c) / 2 ^ 3 + 2147450880), 1%nat).
Proof. intros c Hc. fwf_open HF HFW. fwf_hook. Qed.
Local Ltac fwf_hook_fast :=
  lazymatch goal with
  | |- acc_in RNG (zw ((S + ?c) / 2 ^ 3 + 2147450880), 1%nat) => apply (shAccS c); lia
  | _ => fwf_hook
  end.
Local Ltac sh_rd_fast :=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw ((S + ?c) / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with H : shz0 segs m S ?len |- _ => apply (sh0_rd segs m S len (S + c) H); lia end
            | sh_rd ]
  | _ => sh_rd
  end.
Local Ltac symex_read_hook ::= sh_rd_fast.
Local Ltac symexF_acc_hook0 ::= fwf_hook_fast.

Lemma hw_memsetA : forall regs m s off n (raw : Z),
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m ->
  getr regs 1 = zw raw -> getr regs 2 = zw (sp + -320) -> getr regs 10 = zw (W + off) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw n -> 0 <= raw < 2 ^ 64 -> raw mod 2 = 0 ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  let w' := arr_fill (ds_window s) off n 0 in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memset) : word) m s6a_rom) (mkst R (zw raw) m' s6a_rom)
    /\ RI m' (set_window s w') /\ CSTL (set_window s w') /\ FWX m'
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m s off n raw HRI HW HK HX H1 H2 H10 H11 H12 Hraw Hraw2 Hoff Hn Hon w'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HRI as (Hz & _ & _ & MF & _ & MW & _ & _ & _ & _ & _ & HRM). unfold mapped, FW_STK in MF, MW.
  pose proof (proj2 ROM_local m HRM) as HMI.
  pose proof (SHW_RI _ _ HRI) as (RTC & _ & _ & SSW & _ & _ & _ & _ & SSK & WW & _). unfold FW_STK in SSK.
  destruct Hz as (_ & Hwin & _). unfold dsl_windowA in Hwin. rewrite Kwl in Hwin.
  apart 0%nat 2%nat.
  assert (HSW : stk_shz0 s6a_segs m (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact SSK | lia | lia | lia | lia]. }
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF) as (FI & _ & FK & _ & FW & _ & _ & _ & _ & _ & FWw & _).
  destruct (AMEMSET RNG m regs (W + off) 0 n (zw raw) (sp - 320)
              ltac:(lia) Hn ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply MW; lia)
              ltac:(intros Hp; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact SSW | lia | lia | lia | lia]]
                      | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) ltac:(unfold AM_STK; exact HSW)
              ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia)
              ltac:(apply ret_ok_zw; [lia | exact Hraw2])
              H1 ltac:(change (reg_get regs 2) with (getr regs 2); rewrite H2; f_equal; lia) H10 H11 H12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hp; eapply fwf_wsr_sub; [exact FWw | lia | lia | lia]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hfill & Hag & HSW' & HGR' & HMI').
  replace (zw AddrA.f___asan_memset) with ((waddr! AddrA.f___asan_memset) : word) in Hms by (apply bv_eq; reflexivity).
  symex_pc_lit_in Hms.
  exists R, m'. split; [exact Hms|].
  (* the window's part of the call, on its own: mw *)
  set (mw := wbytes m (zw (W + off)) (repeat (ms_bb 0) (Z.to_nat n))).
  assert (AGW : agree_out [(W + off, n)] m mw).
  { subst mw. apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite repeat_length; lia |].
    rewrite repeat_length, Z2Nat.id by lia. apply sub_franges_here; lia. }
  assert (Hso : same_outside m mw (W + off) (W + off + n)).
  { intros x Hx. subst mw. rewrite wbytes_const_lookup by lia.
    destruct ((W + off <=? bv_unsigned x) && (bv_unsigned x <? W + off + Z.of_nat (Z.to_nat n))) eqn:E; [|reflexivity].
    apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. apply Hx. lia. }
  assert (Hfw : filled mw (W + off) (W + off + n) (ms_bb 0)) by (subst mw; apply filled_wbytes_new'; lia).
  assert (Hagw : agree_out (stk_out (sp - 320) AM_STK) mw m').
  { intros x Hx. subst mw. rewrite wbytes_const_lookup by lia.
    destruct ((W + off <=? bv_unsigned x) && (bv_unsigned x <? W + off + Z.of_nat (Z.to_nat n))) eqn:E.
    - apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Hfill. lia.
    - apply Hag. cbn [in_franges]. intros [Hin|Hin]; [| exact (Hx Hin)].
      apply Bool.andb_false_iff in E as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
  assert (Hl' : arr_len w' = 2 * ws) by (subst w'; rewrite arr_len_fill; exact Kwl).
  assert (HRIW : RI mw (set_window s w')).
  { eapply (RI_updW m mw s w' off (off + n) HRI HK).
    - replace (off + n - off) with n by lia. exact AGW.
    - intros x Hx. subst mw. apply wbytes_grows. exact Hx.
    - lia. - lia. - lia.
    - exact Hl'.
    - pose proof (cells_filled0 s6a_segs m mw W (2 * ws) (arr_get (ds_window s)) off n Hwin Hfw Hso
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hc.
      refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst w'.
      rewrite arr_get_fill. unfold arr_inb. rewrite Kwl.
      destruct (Z.leb_spec off i), (Z.ltb_spec i (off + n)), (Z.ltb_spec i (off + Z.max 0 n)), (Z.leb_spec 0 i),
        (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; lia. }
  assert (HKW : CSTL (set_window s w')) by (apply FillWin6aA.CSTL_set_window; [exact HK | exact Hl']).
  assert (HXW : FWX mw).
  { subst mw. apply FWX_write_other; [exact HX | lia | rewrite repeat_length; lia | rewrite repeat_length; lia]. }
  assert (HSW0 : stk_shz0 s6a_segs mw (sp - 320) 4096).
  { unfold stk_shz0 in *. eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. pose proof HAM as (_ & AMW & _). unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
  pose proof (win_tight mw m' (sp - 320) 4096 ltac:(unfold AM_STK in Hagw; exact Hagw) HSW0
                ltac:(unfold AM_STK in HSW'; exact HSW') ltac:(lia) ltac:(lia) ltac:(lia)) as Hag'.
  destruct (RI_callee mw m' (set_window s w') HRIW HKW HXW Hag'
              (FillWinF6aR.grows_win sp m mw m' Hag' HGR' ltac:(intros x Hx; apply MF; lia)))
    as (HRI' & HX').
  split; [exact HRI'|]. split; [exact HKW|]. split; [exact HX'|]. exact Hfr.
Qed.

(** * high_water's walks (the registers at f + 0x8ec are LREGSA's) *)

(* the reads up to high_water >= window_size: high_water's shadow, window_size's (through its frame slot), the slot
   S + 104, window_size, high_water *)
Definition HWR0 : list (option expr) :=
  [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 104)) 3) (ELit 2147450880)); RVal (ELit 0);
   RVal (EAdd (EVar 32) (ELit 104)); RVal (EVar 41); RVal (EVar 42)].
(* then strstart's shadow (through its slot), lookahead's shadow, strstart, the slot S + 180, lookahead *)
Definition HWR1 : list (option expr) :=
  HWR0 ++ [RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
           RVal (EVar 43); RVal (EAdd (EVar 32) (ELit 180)); RVal (EVar 44)].
(* then the window field's shadow, the slot S + 96, the window *)
Definition HWR2 : list (option expr) :=
  HWR1 ++ [RVal (ELit 0); RVal (EAdd (EVar 32) (ELit 96)); RVal (EVar 34)].

(*                   (2) (proof only): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six
   side assertions are left open (first branch idtac) and closed by their own sentences `6: fo_acc. 5: fo_sok.
   4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.` (the branch tactics word for word); method after             *)
Local Ltac fo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac fo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac fo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac fo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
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
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac run_hw s dirs rds :=
  let pins := eval vm_compute in LPA in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 2 ^ 64); (43%nat, 65537);
       (44%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; ds_window_size s; ds_high_water s; ds_strstart s; ds_lookahead s] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_hw HRI HW HK HL :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C5944 := fresh "C5944" in let C104 := fresh "C104" in let C172 := fresh "C172" in
    let C180 := fresh "C180" in let C96 := fresh "C96" in
    cellS Hz dsl_high_water C5944; cellS Hz dsl_window_size C104; cellS Hz dsl_strstart C172;
    cellS Hz dsl_lookahead C180; cellS Hz dsl_window C96;
    unfold cell in C5944, C104, C172, C180, C96
  end;
  apart 0%nat 1%nat; apart 0%nat 2%nat; apart 1%nat 2%nat.

(** high_water >= window_size: nothing to zero *)
Lemma hw_doneA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> ds_window_size s <= ds_high_water s ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom)
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hge. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  run_hw s [false; false; true] HWR0.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  (*                   (proof only): the closer sweep one sentence per goal, last first (8 goals, the main goal included); the old sweep after them *)
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  all: try solve [hw_close].
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; split; [regkeep Hfr; assumption | fr_weak Hfr]
  end.
Qed.

(* the register goals of a run's end: kept, or the run's value *)
Local Ltac reg_goal HR Hfr :=
  first [ regkeep Hfr; assumption
        | let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
          rewrite Ax; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia] ].

Local Ltac hw_regs :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; repeat split; first [reg_goal HR Hfr | fr_weak Hfr]
  end.

(** high_water < curr: zero min(window_size - curr, WIN_INIT) bytes at curr; the call *)
Lemma hw_call1A : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_high_water s < ds_strstart s + ds_lookahead s ->
  let curr := ds_strstart s + ds_lookahead s in
  let init := if 258 <? ds_window_size s - curr then 258 else ds_window_size s - curr in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f___asan_memset) : word) m s6a_rom)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x9a8)) /\ getr R 2 = zw (sp + -320)
    /\ getr R 10 = zw (W + curr) /\ getr R 11 = zw 0 /\ getr R 12 = zw init
    /\ getr R 8 = zw init /\ getr R 9 = zw curr
    /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (S + 5952)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hlt Hc curr init. subst init curr. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
           else ds_window_size s - (ds_strstart s + ds_lookahead s))
    with (if ds_window_size s - (ds_strstart s + ds_lookahead s) <? 258
          then ds_window_size s - (ds_strstart s + ds_lookahead s) else 258)
    by (destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))),
                 (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258); lia).
  destruct (Z.ltb_spec (ds_window_size s - (ds_strstart s + ds_lookahead s)) 258) as [I1|I1].
  - run_hw s [false; false; false; false; false; false; true; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; false; false; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
Qed.

(** curr <= high_water < curr + WIN_INIT: zero up to curr + WIN_INIT (at most to the window's end); the call *)
Lemma hw_call2A : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_strstart s + ds_lookahead s <= ds_high_water s ->
  ds_high_water s < ds_strstart s + ds_lookahead s + 258 ->
  let init := ds_strstart s + ds_lookahead s + 258 - ds_high_water s in
  let init := if ds_window_size s - ds_high_water s <? init then ds_window_size s - ds_high_water s else init in
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! AddrA.f___asan_memset) : word) m s6a_rom)
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x9f8)) /\ getr R 2 = zw (sp + -320)
    /\ getr R 10 = zw (W + ds_high_water s) /\ getr R 11 = zw 0 /\ getr R 12 = zw init
    /\ getr R 8 = zw init
    /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ getr R 20 = zw (S + 5952)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hlt Hc1 Hc2 init0 init. subst init init0. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  replace (if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
           then ds_window_size s - ds_high_water s else ds_strstart s + ds_lookahead s + 258 - ds_high_water s)
    with (if ds_strstart s + ds_lookahead s + 258 - ds_high_water s <? ds_window_size s - ds_high_water s
          then ds_strstart s + ds_lookahead s + 258 - ds_high_water s else ds_window_size s - ds_high_water s)
    by (destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)),
                 (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s));
        lia).
  destruct (Z.ltb_spec (ds_strstart s + ds_lookahead s + 258 - ds_high_water s) (ds_window_size s - ds_high_water s))
    as [I1|I1].
  - run_hw s [false; false; false; false; false; true; false; true; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
  - run_hw s [false; false; false; false; false; true; false; false; false] HWR2.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
    (*                   (proof only): the closer sweep one sentence per goal, last first (13 goals, the main goal included); the old sweep after them *)
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
    all: try solve [hw_close].
    fwa_unhide. hw_regs.
Qed.

(** curr + WIN_INIT <= high_water < window_size: nothing to zero *)
Lemma hw_skipA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ds_high_water s < ds_window_size s -> ds_strstart s + ds_lookahead s + 258 <= ds_high_water s ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom)
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hlt Hc. open_hw HRI HW HK HL.
  clear HROM. fwa_hide.
  run_hw s [false; false; false; false; false; true; true] HWR1.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  (*                   (proof only): the closer sweep one sentence per goal, last first (11 goals, the main goal included); the old sweep after them *)
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [hw_close] end.
  all: try solve [hw_close].
  fwa_unhide. hw_regs.
Qed.

(** after the first call: high_water = curr + init *)
Lemma hw_fin1A : forall regs m s init curr,
  RI m s -> CSTL s -> getr regs 2 = zw (sp + -320) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  getr regs 20 = zw (S + 5952) -> getr regs 8 = zw init -> getr regs 9 = zw curr ->
  0 <= init <= 258 -> 0 <= curr <= 65536 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x9a8)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word)
                    (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) s6a_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (curr + init))) (set_high_water s (curr + init))
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s init curr HRI HK H2 H18 H20 H8 H9 Hi Hc. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM. fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false] [RVal (ELit 0)]
      [(2, EAdd (EVar 33) (ELit (-320))); (18, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (20, EAdd (EVar 32) (ELit 5952)); (8, EVar 34); (9, EVar 35)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; curr] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    replace (init + curr) with (curr + init) in Hms by lia;
    exists R; split; [exact Hms|];
    split; [apply RI_high_water; [exact HRI | exact HK] |]; split; [regkeep Hfr; exact H2 | fr_weak Hfr]
  end.
Qed.

(** after the second call: high_water += init *)
Lemma hw_fin2A : forall regs m s init,
  RI m s -> CSTL s -> 0 <= ds_high_water s < 65536 ->
  getr regs 2 = zw (sp + -320) -> getr regs 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) ->
  getr regs 20 = zw (S + 5952) -> getr regs 8 = zw init -> 0 <= init <= 258 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x9f8)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word)
                    (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) s6a_rom)
    /\ RI (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 (ds_high_water s + init))) (set_high_water s (ds_high_water s + init))
    /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s init HRI HK Hhw H2 H18 H20 H8 Hi. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  open_ri HRI. clear HROM.
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ => cellS Hz dsl_high_water C5944; unfold cell in C5944 end.
  fwa_hide.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false; true] [RVal (ELit 0); RVal (EVar 35)]
      [(2, EAdd (EVar 33) (ELit (-320))); (18, EAdd (EShr (EAdd (EVar 32) (ELit 5952)) 3) (ELit 2147450880));
       (20, EAdd (EVar 32) (ELit 5952)); (8, EVar 34)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 259); (35%nat, 65537)] NoRegions
      [S; sp; init; ds_high_water s] NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  fwa_unhide.
  lazymatch goal with Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [apply RI_high_water; [exact HRI | exact HK] |]; split; [regkeep Hfr; exact H2 | fr_weak Hfr]
  end.
Qed.

(** high_water's whole block: fill_window_high, from f + 0x8ec to the epilogue *)
Lemma hw_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSA regs ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m' s6a_rom)
    /\ RI m' (fill_window_high s) /\ getr R 2 = zw (sp + -320)
    /\ (forall r : reg, reg_in r FillWinF6aC.fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HX HL. open_fw. open_wf HW.
  unfold fill_window_high, WIN_INIT, MAX_MATCH.
  destruct (Z.ltb_spec (ds_high_water s) (ds_window_size s)) as [Hlt|Hge].
  2: { destruct (hw_doneA regs m s HRI HW HK HL Hge) as (R & Hms & A2 & Hfr).
       exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr]. }
  cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)) as [C1|C1].
  - destruct (hw_call1A regs m s HRI HW HK HL Hlt C1) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A9 & A18 & A20 & Hfr1).
    set (init := if 258 <? ds_window_size s - (ds_strstart s + ds_lookahead s) then 258
                 else ds_window_size s - (ds_strstart s + ds_lookahead s)) in *.
    assert (Hi : 0 <= init <= 258 /\ ds_strstart s + ds_lookahead s + init <= 2 * ws).
    { subst init. destruct (Z.ltb_spec 258 (ds_window_size s - (ds_strstart s + ds_lookahead s))); lia. }
    rewrite (wrap32_id init) by lia.
    destruct (hw_memsetA R1 m s (ds_strstart s + ds_lookahead s) init (addr! (AddrA.f_fill_window + 0x9a8))
                HRI HW HK HX A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & Hfr2).
    symex_pc_lit_in Hms2.
    destruct (hw_fin1A R2 m2 _ init (ds_strstart s + ds_lookahead s) HRI2 HK2
                ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
                ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & HRI3 & B2 & Hfr3).
    eexists R3, _. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact B2 | FillWinF6aC.fw_chain].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)) as [C2|C2].
    + destruct (hw_call2A regs m s HRI HW HK HL Hlt C1 C2) as (R1 & Hms1 & A1 & A2 & A10 & A11 & A12 & A8 & A18 & A20 & Hfr1).
      set (init := if ds_window_size s - ds_high_water s <? ds_strstart s + ds_lookahead s + 258 - ds_high_water s
                   then ds_window_size s - ds_high_water s
                   else ds_strstart s + ds_lookahead s + 258 - ds_high_water s) in *.
      assert (Hi : 0 <= init <= 258 /\ ds_high_water s + init <= 2 * ws).
      { subst init.
        destruct (Z.ltb_spec (ds_window_size s - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s));
          lia. }
      rewrite (wrap32_id init) by lia.
      destruct (hw_memsetA R1 m s (ds_high_water s) init (addr! (AddrA.f_fill_window + 0x9f8))
                  HRI HW HK HX A1 A2 A10 A11 A12 ltac:(lia) ltac:(reflexivity) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & Hfr2).
      symex_pc_lit_in Hms2.
      destruct (hw_fin2A R2 m2 _ init HRI2 HK2 ltac:(dsred; lia)
                  ltac:(rewrite (Hfr2 2%bv eq_refl); exact A2) ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18)
                  ltac:(rewrite (Hfr2 20%bv eq_refl); exact A20) ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8)
                  ltac:(lia))
        as (R3 & Hms3 & HRI3 & B2 & Hfr3).
      eexists R3, _. split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact B2 | FillWinF6aC.fw_chain].
    + destruct (hw_skipA regs m s HRI HW HK HL Hlt ltac:(lia)) as (R & Hms & A2 & Hfr).
      exists R, m. split; [exact Hms|]. split; [exact HRI|]. split; [exact A2 | exact Hfr].
Qed.

(** * The epilogue: the saved registers back, sp += 320, ret *)

Definition fwCE : cfg :=
  CFG [] [] [EVar 33%nat] [(addr! (AddrA.f_fill_window + 0x14c))] [].

Definition restoredA : list reg := [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Lemma epiA : forall regs m s,
  RI m s -> getr regs 2 = zw (sp + -320) ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0xa18)) : word) m s6a_rom) (mkst R ra m s6a_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r : reg, reg_in r restoredA = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI H2. open_fw.
  pose proof HRI as (_ & HFs & _ & MF & _). unfold FillWin6aA.FWSA, FillWin6aA.fs_list in HFs.
  cbn [FillWin6aA.slots] in HFs. open_slots HFs. unfold mapped, FW_STK in MF. clear HRI HROM.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (u64_range ra) as U1. pose proof (u64_range (getr regs0 8)) as U8.
  pose proof (u64_range (getr regs0 9)) as U9. pose proof (u64_range (getr regs0 18)) as U18.
  pose proof (u64_range (getr regs0 19)) as U19. pose proof (u64_range (getr regs0 20)) as U20.
  pose proof (u64_range (getr regs0 21)) as U21. pose proof (u64_range (getr regs0 22)) as U22.
  pose proof (u64_range (getr regs0 23)) as U23. pose proof (u64_range (getr regs0 24)) as U24.
  pose proof (u64_range (getr regs0 25)) as U25. pose proof (u64_range (getr regs0 26)) as U26.
  pose proof (u64_range (getr regs0 27)) as U27.
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCE 20%nat NoDirs
      [RVal (EVar 33); RVal (EVar 34); RVal (EVar 35); RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39);
       RVal (EVar 40); RVal (EVar 41); RVal (EVar 42); RVal (EVar 43); RVal (EVar 44); RVal (EVar 45)]
      [(2, EAdd (EVar 32) (ELit (-320)))]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 64); (34%nat, 2 ^ 64); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
       (44%nat, 2 ^ 64); (45%nat, 2 ^ 64)] NoRegions
      [sp; bv_unsigned ra; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
       bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21);
       bv_unsigned (getr regs0 22); bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24);
       bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26); bv_unsigned (getr regs0 27)] NoVals F0 F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.
    6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [hw_close].
  all: try solve [intros; unfold F0; lia].
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [let A := fresh "A" in symex_reg HR (2%bv : reg) as A; rewrite A; f_equal; lia|];
    repeat match goal with
           | |- _ /\ _ => split; [let A := fresh "A" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as A end;
                                  exact A|]
           end;
    fr_weak Hfr
  end.
Qed.

End Walk.
End FXG.
