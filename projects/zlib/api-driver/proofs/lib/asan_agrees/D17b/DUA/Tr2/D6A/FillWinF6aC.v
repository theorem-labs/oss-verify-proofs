(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aC.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aC. *)
(*                            's D6A/FillWinF6aC replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, read_buf (inlined into fill_window on
   ASan; the twin of               ): from the no-slide join (f + 0x370): avail_in = 0 leaves the loop (f + 0x8ec);
   more = 0 reads nothing (to f + 0x514); otherwise avail_in -= len and __asan_memcpy copies len input bytes into the
   window at strstart + lookahead (back at f + 0x41c), the checksum by wrap (adler32 at 1, crc32 at 2, the proved
   AUB21 contracts), then next_in and total_in += len (to f + 0x514). *)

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

(** every register but x0, gp and tp: what a piece of fill_window may change (its frame keeps the other three) *)
Definition fwk : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* a composed frame: getr R r back to getr regs r through each piece's frame in the context *)
Ltac fw_chain :=
  let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr;
  repeat match goal with
         | H : forall x : reg, reg_in x ?l = false -> getr ?A x = getr ?B x |- getr ?A r = _ =>
             rewrite (H r) by (eapply reg_in_sub; [|exact Hr]; reflexivity)
         end;
  reflexivity.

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
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (FillWin6aA.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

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

(* the read_buf head's reads: the strm field and avail_in, then the window, strstart, lookahead, next_in, each behind
   its shadow check (the second check of avail_in's shadow repeats a cached read) *)
Definition RBH0 : list (option expr) :=
  [RVal (EAdd (EShr (EVar 32) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 41)].
Definition RBH1 : list (option expr) :=
  RBH0 ++ [RVal (ELit 0); RVal (EAdd (EShr (EAdd (EVar 32) (ELit 172)) 3) (ELit 2147450880)); RVal (ELit 0);
           RVal (EAdd (EVar 32) (ELit 96)); RVal (EVar 34); RVal (ELit 0); RVal (EVar 42)].
Definition RBH2 : list (option expr) :=
  RBH1 ++ [RVal (EVar 43); RVal (ELit 0); RVal (EAdd (EVar 38) (EVar 44))].

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

Local Ltac sz_close :=
  lazymatch goal with
  | |- szwrap 32 ?a mod 2 ^ 64 <> 0 =>
      let E := fresh "E" in intros E; apply (proj1 (szwrap32_u64_zero a ltac:(lia))) in E; lia
  | |- szwrap 32 ?a mod 2 ^ 64 = 0 => apply (proj2 (szwrap32_u64_zero a ltac:(lia))); lia
  | |- context [szwrap 32 ?a mod 2 ^ 64] => rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 a) by lia; destruct (Z.ltb_spec a (2 ^ 31)); lia
  end.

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
Local Ltac fo_acc_pre := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac fo_sok_pre := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end.
Local Ltac fo_sok_one := try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac fo_sc_pre := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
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
Local Ltac run_rb s more dirs rds :=
  let pins := eval vm_compute in (LPA ++ [(8, EVar 45)]) in
  let rdv := eval vm_compute in rds in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs fwCA 60%nat dirs rdv pins
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 2 ^ 32); (42%nat, 65537); (43%nat, 65537);
       (44%nat, 2 ^ 63); (45%nat, 65537)] NoRegions
      [S; sp; W; PV; HD; strm; INP; ws; hs; cs_avail_in (ds_strm s); ds_strstart s; ds_lookahead s;
       cs_next_in (ds_strm s); more] NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac open_rb HRI HW HK HL H8 :=
  open_fw; open_wf HW;
  let Kwl := fresh "Kwl" in let Kpl := fresh "Kpl" in let Khl := fresh "Khl" in let Kin := fresh "Kin" in
  let Kwr := fresh "Kwr" in let Kws := fresh "Kws" in let Khs := fresh "Khs" in
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs);
  let KIL := fresh "KIL" in pose proof (f_equal (@arr_len Z) Kin) as KIL; cbn beta in KIL;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let UB := fresh "UB" in pose proof HUB as UB;
  destruct UB as [US8 US1 UST1 UST8 UHD2 UPV2 UINP];
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31);
  open_ri HRI;
  lazymatch goal with Hz : zst _ _ _ _ _ _ _ _ _ |- _ =>
    let C0 := fresh "C0" in let C96 := fresh "C96" in let C172 := fresh "C172" in let C180 := fresh "C180" in
    cellS Hz dsl_strm C0; rewrite Z.add_0_r in C0; cellS Hz dsl_window C96; cellS Hz dsl_strstart C172;
    cellS Hz dsl_lookahead C180; unfold cell in C0, C96, C172, C180;
    let Zs := fresh "Zs" in pose proof Hz as (_ & _ & _ & _ & Zs & _);
    let Z8 := fresh "Z8" in let Z0 := fresh "Z0" in
    pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8; pose proof (zsl_next_in s6a_segs _ _ _ _ _ Zs) as Z0; rewrite Z.add_0_r in Z0;
    unfold cell in Z8, Z0
  end;
  apart 0%nat 1%nat; apart 0%nat 5%nat; apart 1%nat 5%nat.

(** avail_in = 0: leave the loop *)
(*                   (proof only): side-goal shapes that cost 5-8 s each in the closer sweeps (fwa_lia's div/mod tries
   over every hidden fact), proved once from HAM's band (LayoutA.amem_rng: LowMem or HighMem below 2^47) *)
Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Lemma shZ_out : forall k, 0 <= k <= zsl_SIZE ->
  p_strm p / 2 ^ 3 + 2147450881 <= p_strm p \/ p_strm p + k <= p_strm p / 2 ^ 3 + 2147450880.
Proof.
  intros k Hk. pose proof HAM as (_ & _ & _ & _ & A5 & _). unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in A5, Hk.
  destruct A5 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  end.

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

(*                   (proof only): lia without the restored disjunction facts first (profile z77: the finisher's 13
   lias spent 14 s in xlia over them), plain lia otherwise *)
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
(*                   (proof only,       z90): one side goal of a run, by its shape: sz_close first on the szwrap goals
   (5.1-5.7 s each behind fwaF_close's failing tries), shZ_out on the z_stream separation; fails at once on the main
   continuation goal; else the old closer list *)
Local Ltac rb_close :=
  lazymatch goal with
  | |- context [mstepsF _ _ _ _] => fail
  | |- context [szwrap 32 _ mod 2 ^ 64] => first [sz_close | fwa_shape | fwaF_close]
  | |- p_strm p / 2 ^ 3 + 2147450881 <= p_strm p \/ p_strm p + ?k <= p_strm p / 2 ^ 3 + 2147450880 =>
      first [apply (shZ_out k); unfold zsl_SIZE; lia | fwa_shape | fwaF_close | sz_close]
  | _ => first [fwa_shape | fwaF_close | sz_close]
  end.

Lemma rb_exitA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> getr regs 8 = zw more -> 0 <= more <= 2 * ws ->
  cs_avail_in (ds_strm s) = 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x920)) : word) m s6a_rom)
    /\ LREGSA R
    /\ (forall r : reg, reg_in r [10; 11; 12; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s more HRI HW HK HL H8 Hm Hai. open_rb HRI HW HK HL H8.
  clear HROM. fwa_hide.
  run_rb s more [false; false; true] RBH0.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        5 accesses, 6 stack-region goals, 8 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
  6: try symexF_acc.
  5: fo_sok_pre.
  10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one.
  6: fo_sok_one. 5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto.
  4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (9 goals, the main goal included); the old sweep after them *)
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity] | fr_weak Hfr]
  end.
Qed.

(** the registers at f + 0x514 (lookahead += n): LREGSA's, with s8 holding n and s5 free *)
Definition LREGSN (R : bvmap 5 word) (n : Z) : Prop :=
  getr R 2 = zw (sp + -320) /\ getr R 9 = zw (S + 180)
  /\ getr R 18 = zw 2147450880 /\ getr R 19 = zw (S + 172) /\ getr R 20 = zw (S + 5932)
  /\ getr R 23 = zw (S + 80) /\ getr R 24 = zw n
  /\ getr R 25 = zw S /\ getr R 26 = zw (S + 88) /\ getr R 27 = zw (S + 128)
  /\ getr R 1 = zw ((S + 180) / 2 ^ 3 + 2147450880) /\ getr R 30 = zw (S + 120) /\ getr R 31 = zw (S + 112).

(** more = 0: nothing to read *)
Lemma rb_zeroA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> getr regs 8 = zw more -> more = 0 ->
  cs_avail_in (ds_strm s) <> 0 ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x538)) : word) m s6a_rom)
    /\ LREGSN R 0
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15; 22; 24]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s more HRI HW HK HL H8 Hm Hai. open_rb HRI HW HK HL H8.
  clear HROM. fwa_hide.
  run_rb s more [false; false; false; false; false; false; false; true] RBH1.
  (*                   (2) (proof only): run branches one element per sentence, last first (count        12 accesses, 9 stack-region goals, 20 side conditions; 0 = one sentence) *)
  6: fo_acc_pre.
  17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc.
  13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc.
  9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
  5: fo_sok_pre.
  13: fo_sok_one. 12: fo_sok_one. 11: fo_sok_one. 10: fo_sok_one.
  9: fo_sok_one. 8: fo_sok_one. 7: fo_sok_one. 6: fo_sok_one.
  5: fo_sok_one.
  4: fo_fb. 3: fo_vb. 2: fo_pins.
  1: fo_sc_pre.
  20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto. 18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto.
  16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto. 14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto.
  12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto. 10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto.
  8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto. 6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto.
  4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto. 2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
  (*                   (proof only): the closer sweep one sentence per goal, last first (14 goals, the main goal included); the old sweep after them *)
  14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
  all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    let A24 := fresh "A24" in symex_reg HR (24%bv : reg) as A24;
    split; [unfold LREGSN; repeat split; first [rewrite A24; f_equal; lia_nd | regkeep Hfr; assumption] | fr_weak Hfr]
  end.
Qed.

(** read_buf's callee-saved registers, from the copy to the tail: s3 = s8 = len, s6 = strm, s7 = &strstart,
    s9 = strm's shadow, s0 = the copy's destination *)
Definition RBREGS (R : bvmap 5 word) (len dst : Z) : Prop :=
  getr R 2 = zw (sp + -320) /\ getr R 18 = zw 2147450880 /\ getr R 20 = zw (S + 5932)
  /\ getr R 26 = zw (S + 88) /\ getr R 27 = zw (S + 128)
  /\ getr R 19 = zw len /\ getr R 22 = zw strm /\ getr R 23 = zw (S + 172) /\ getr R 24 = zw len
  /\ getr R 25 = zw (strm / 2 ^ 3 + 2147450880) /\ getr R 8 = zw dst.

Lemma RBREGS_via : forall regs R (l : list reg) len dst,
  RBREGS regs len dst -> (forall r : reg, reg_in r l = false -> getr R r = getr regs r) ->
  forallb (fun r : reg => negb (reg_in r l)) [2; 18; 20; 26; 27; 19; 22; 23; 24; 25; 8]%bv = true ->
  RBREGS R len dst.
Proof.
  intros regs R l len dst (A2 & A18 & A20 & A26 & A27 & A19 & A22 & A23 & A24 & A25 & A8) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X2 & X18 & X20 & X26 & X27 & X19 & X22 & X23 & X24 & X25 & X8 & _).
  unfold RBREGS. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

Definition rb_len (s : deflate_state) (more : Z) : Z :=
  if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s).

Local Ltac regval := lazymatch goal with |- getr ?R ?r = _ => match goal with H : getr R r = _ |- _ => rewrite H end end.

Lemma zext32_s : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof. intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. Qed.

Local Ltac rbc_fin Esz HRIa HX HK :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    try (rewrite Esz in Hms by lia_nd);
    eexists R, _; split; [exact Hms|];
    split; [exact HRIa|];
    split; [lazymatch goal with |- FillWin6aA.CSTL _ ?x => try unfold x end; unfold FillWin6aA.CSTL in *; dsred; exact HK|];
    split; [apply FWX_write_other; [exact HX | lia_nd | rewrite ?length_Z_to_le_bytes; lia_nd | rewrite ?length_Z_to_le_bytes; lia_nd]|];
    let A8 := fresh "A8" in let A19 := fresh "A19" in let A22 := fresh "A22" in let A23 := fresh "A23" in
    let A24 := fresh "A24" in let A25 := fresh "A25" in let A1 := fresh "A1" in let A10 := fresh "A10" in
    let A11 := fresh "A11" in let A12 := fresh "A12" in
    symex_reg HR (8%bv : reg) as A8; symex_reg HR (19%bv : reg) as A19; symex_reg HR (22%bv : reg) as A22;
    symex_reg HR (23%bv : reg) as A23; symex_reg HR (24%bv : reg) as A24; symex_reg HR (25%bv : reg) as A25;
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (10%bv : reg) as A10; symex_reg HR (11%bv : reg) as A11;
    symex_reg HR (12%bv : reg) as A12;
    split;
    [ unfold RBREGS; repeat split;
      first [ regkeep Hfr; assumption
            | regval; rewrite ?szwrap32_small by lia_nd; rewrite ?zext32_s by lia_nd; rewrite ?Z.mod_small by lia_nd; f_equal; lia_nd ] |];
    split; [regkeep Hfr; assumption|]; split; [regkeep Hfr; assumption|];
    split; [exact A1|]; split; [rewrite A10; f_equal; lia_nd|]; split; [rewrite A11; f_equal; lia_nd|];
    split; [rewrite A12; rewrite ?zext32_s by lia_nd; rewrite ?Z.mod_small by lia_nd; f_equal; lia_nd | fr_weak Hfr]
  end.

(** avail_in, more > 0: avail_in -= len, then the __asan_memcpy call (window + strstart + lookahead <- next_in) *)
Lemma rb_callA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSA regs -> getr regs 8 = zw more ->
  0 < more <= 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let len := rb_len s more in
  let dst := W + (ds_strstart s + ds_lookahead s) in
  let sa := set_strm s (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len)) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                 (mkst R ((waddr! AddrA.f___asan_memcpy) : word) m' s6a_rom)
    /\ RI m' sa /\ CSTL sa /\ FWX m' /\ RBREGS R len dst /\ getr R 9 = zw (S + 180) /\ getr R 21 = zw 2
    /\ getr R 1 = zw (addr! (AddrA.f_fill_window + 0x440)) /\ getr R 10 = zw dst
    /\ getr R 11 = zw (INP + cs_next_in (ds_strm s)) /\ getr R 12 = zw len
    /\ (forall r : reg, reg_in r fwk = false -> getr R r = getr regs r).
Proof.
  intros regs m s more HRI HW HK HX HL H8 Hm Hai len dst sa. open_rb HRI HW HK HL H8.
  assert (Elen : len = (if more <? cs_avail_in (ds_strm s) then more else cs_avail_in (ds_strm s))) by reflexivity.
  assert (Hlen : 0 < len <= cs_avail_in (ds_strm s) /\ len <= more) by (rewrite Elen; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
  clearbody len.
  lazymatch goal with Zs : zsl_scalars _ _ _ _ _ _ |- _ =>
    pose proof (RI_updZ m s 8 4%nat (cs_avail_in (ds_strm s) - len) (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - len))
                  HRI HK ltac:(apply zsl_upd_avail_in; [exact Zs | lia_nd | unfold zsl_SIZE; lia_nd]) eq_refl
                  ltac:(unfold FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia_nd | apply sub_franges_later ])
                  ltac:(lia_nd) ltac:(unfold zsl_SIZE; cbn; lia_nd)) as HRIa
  end.
  fold sa in HRIa.
  clear HROM. fwa_hide.
  assert (Esz : forall x, x = len ->
            Z_to_le_bytes 4 (szwrap 32 (cs_avail_in (ds_strm s) - x)) = Z_to_le_bytes 4 (cs_avail_in (ds_strm s) - len)).
  { intros x ->. apply Z_to_le_bytes_eqm. change (2 ^ (8 * Z.of_nat 4)) with (2 ^ 32). rewrite szwrap_eqm by lia. reflexivity. }
  destruct (Z.ltb_spec (cs_avail_in (ds_strm s)) more) as [Lt|Ge].
  - assert (EL : len = cs_avail_in (ds_strm s)) by (rewrite Elen; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    run_rb s more [false; false; false; false; false; false; true; false; false; false] RBH2.
    (*                   (2) (proof only): run branches one element per sentence, last first (count        17 accesses, 11 stack-region goals, 26 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
    18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
    14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one.
    11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
    7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (16 goals, the main goal included); the old sweep after them *)
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
    fwa_unhide. replace (Z_to_le_bytes 4 0) with (Z_to_le_bytes 4 (cs_avail_in (ds_strm s) - len)) in Hms by (f_equal; lia_nd).
    rbc_fin Esz HRIa HX HK.
  - assert (EL : len = more) by (rewrite Elen; destruct (Z.ltb_spec more (cs_avail_in (ds_strm s))); lia).
    run_rb s more [false; false; false; false; false; false; false; false; false; false] RBH2.
    (*                   (2) (proof only): run branches one element per sentence, last first (count        17 accesses, 11 stack-region goals, 26 side conditions; 0 = one sentence) *)
    6: fo_acc_pre.
    22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
    18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc.
    14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc.
    6: try symexF_acc.
    5: fo_sok_pre.
    15: fo_sok_one. 14: fo_sok_one. 13: fo_sok_one. 12: fo_sok_one.
    11: fo_sok_one. 10: fo_sok_one. 9: fo_sok_one. 8: fo_sok_one.
    7: fo_sok_one. 6: fo_sok_one. 5: fo_sok_one.
    4: fo_fb. 3: fo_vb. 2: fo_pins.
    1: fo_sc_pre.
    26: symex_cbn; symex_auto. 25: symex_cbn; symex_auto. 24: symex_cbn; symex_auto. 23: symex_cbn; symex_auto.
    22: symex_cbn; symex_auto. 21: symex_cbn; symex_auto. 20: symex_cbn; symex_auto. 19: symex_cbn; symex_auto.
    18: symex_cbn; symex_auto. 17: symex_cbn; symex_auto. 16: symex_cbn; symex_auto. 15: symex_cbn; symex_auto.
    14: symex_cbn; symex_auto. 13: symex_cbn; symex_auto. 12: symex_cbn; symex_auto. 11: symex_cbn; symex_auto.
    10: symex_cbn; symex_auto. 9: symex_cbn; symex_auto. 8: symex_cbn; symex_auto. 7: symex_cbn; symex_auto.
    6: symex_cbn; symex_auto. 5: symex_cbn; symex_auto. 4: symex_cbn; symex_auto. 3: symex_cbn; symex_auto.
    2: symex_cbn; symex_auto. 1: symex_cbn; symex_auto.
    (*                   (proof only): the closer sweep one sentence per goal, last first (16 goals, the main goal included); the old sweep after them *)
    16: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    15: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    14: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    13: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    12: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    11: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    10: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    9: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    8: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    7: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    6: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    5: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    4: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    3: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    2: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    1: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.
    all: lazymatch goal with |- context [mstepsF _ _ _ _] => idtac | _ => try solve [rb_close] end.   (*                    the closer sweep skips the main continuation goal (proof only) *)
    fwa_unhide. rbc_fin Esz HRIa HX HK.
Qed.

End Walk.
End FXG.
