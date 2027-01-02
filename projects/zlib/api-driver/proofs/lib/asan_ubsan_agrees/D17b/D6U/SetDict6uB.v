(*         (ZD2_U, deflateSetDictionary,           ): part B, the insert loop (deflateSetDictionary + 0x200 .. + 0x2ac):
   one pass of `do { UPDATE_HASH(ins_h, window[str + 2]); prev[str & w_mask] = head[ins_h]; head[ins_h] = str; str++; }
   while (--n)` is Deflate.setdict_inner's step, over SetDict6uA's SRI. FillWin6uC's il_step / il_fin (fill_window's
   insert loop: the same three stores in the same order) are the template. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u FillWin6uA SetDict6uA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof using . intros P H; exact H. Qed.

Section SDB.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc 272 mem S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis ROM_local : rom_local6u ROM.
Hypothesis HUB : ub_pre S p zp.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6uA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6U_LO <= x < IMG6U_HI -> False.
Local Abbreviation SRI := (SetDict6uA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6uA.SC ds).
Local Abbreviation SRI_ins_h := (SetDict6uA.SRI_ins_h mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_updPV := (SetDict6uA.SRI_updPV mem S sp p zp ds ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation SRI_updHD := (SetDict6uA.SRI_updHD mem S sp p zp ds ROM HFW PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

(** the walk's configuration: deflateSetDictionary's loop pcs *)
Definition sdC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrU.f_deflateSetDictionary + 0x204)); (addr! (AddrU.f_deflateSetDictionary + 0x224));
       (addr! (AddrU.f_deflateSetDictionary + 0x2d0)); (addr! (AddrU.f_deflateSetDictionary + 0x2e8));
       (addr! (AddrU.f_deflateSetDictionary + 0x32c)); AddrU.f_fill_window] [].

(** the registers the loop keeps: s0 = the state, sp, s6 = 31 (hash_shift's bound), s7 = 2 (MIN_MATCH - 1)
    (zlib 1.4's image: one register up from 1.3.1's s5 / s6; s5 now holds the saved next_in) *)
Definition SP : list (Z * expr) := [(8, EVar 32); (2, EVar 33); (22, ELit 31); (23, ELit 2)].
Definition SB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63 + 1); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)].

Local Ltac sc_close :=
  cbn [fam] in *; change (2 ^ 1) with 2 in *; zmod_bounds;
  first [ assumption
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | zcond_close
        | fam_bounds
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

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
Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (SP ++ pinsx) in
  let vb := eval vm_compute in (SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

Local Ltac run_open fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (SP ++ pinsx) in
  let vb := eval vm_compute in (SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
(** the loop's registers: s0 = S, a0 = hash_shift, a1 = str, a2 = window, a3 = n, a4 = ~window, a5 = ins_h *)
Definition IREGS (regs : bvmap 5 word) (s : deflate_state) (str n : Z) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 31 /\ getr regs 23 = zw 2
  /\ getr regs 10 = zw (ds_hash_shift s) /\ getr regs 11 = zw str /\ getr regs 12 = zw W
  /\ getr regs 13 = zw n /\ getr regs 14 = zw (18446744073709551615 - W) /\ getr regs 15 = zw (ds_ins_h s).

(** what the loop needs of the state: hash_shift / masks, the window index in range, every array entry in range *)
Definition IINV (s : deflate_state) (str n : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str /\ str + n + 1 < 2 * ws /\ 0 <= ds_ins_h s < 2 ^ 16
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

(** one pass of the loop's body (Deflate.setdict_inner's step) *)
Definition sd_next (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  set_head s2 (arr_set (ds_head s2) h (wrap16 str)).

Definition is_clob : list reg := [5; 6; 7; 11; 13; 15; 16; 17]%bv.

Lemma IREGS_via : forall regs R s s' str n str' n',
  IREGS regs s str n -> ds_hash_shift s' = ds_hash_shift s ->
  (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r) ->
  getr R 11 = zw str' -> getr R 13 = zw n' -> getr R 15 = zw (ds_ins_h s') ->
  IREGS R s' str' n'.
Proof using .
  intros regs R s s' str n str' n' (A8 & A2 & A21 & A22 & A10 & A11 & A12 & A13 & A14 & A15) Esh Hfr B11 B13 B15.
  unfold IREGS. rewrite Esh.
  split; [rewrite (Hfr 8%bv eq_refl); exact A8|]. split; [rewrite (Hfr 2%bv eq_refl); exact A2|].
  split; [rewrite (Hfr 22%bv eq_refl); exact A21|]. split; [rewrite (Hfr 23%bv eq_refl); exact A22|].
  split; [rewrite (Hfr 10%bv eq_refl); exact A10|].
  split; [exact B11|]. split; [rewrite (Hfr 12%bv eq_refl); exact A12|]. split; [exact B13|].
  split; [rewrite (Hfr 14%bv eq_refl); exact A14 | exact B15].
Qed.

(* after the body's run: the three stores (ins_h, prev[str & w_mask], head[ins_h]) as SRI updates, then the loop's
   registers and invariant one pass later (FillWin6uC.il_fin without insert / LREGS) *)
(*      (      , G02 for              ): sd_fin as three sentences sd_fin_a. sd_fin_b. sd_fin_c. (                            ,
                   ): the same tactics on the same goals in the same order, cut at the HRI2 / HRI3 asserts (each assert's second
   branch moves to the next piece). sd_fin_a and sd_fin_b end with a marker l1_fin_mark (m, s, str, regs, n) of sd_fin_a's match
   values; the next piece matches the same hypotheses through it (HK pinned to s), binds the earlier pieces' facts it names by
   pattern, then clears it. *)
Local Definition l1_fin_mark {A : Type} (a : A) : Prop := True.
Local Ltac sd_fin_a :=
  lazymatch goal with
  | X := _ : Z, Y := _ : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : SetDict6uA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6uA.SC _ _, I11 : getr _ 11 = zw ?str,
    I13 : getr ?regs 13 = zw ?n,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    eexists R, _; split; [exact Hms|];
    repeat match goal with H : hidden _ |- _ => unfold hidden in H end;
    fold X; fold Y;
    rewrite (Z_to_le_bytes_eqm 2 (pb (ds_head s) X) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    pose proof (SRI_ins_h m s X HRI HK) as HRI1; fold s1 in HRI1;
    (*      (      , G02 for              ): the SC/CSTL side proofs try tauto on HK alone first (clear - HK), then the original full-context tauto *)
    assert (HK1 : SC s1) by (subst s1; unfold SetDict6uA.SC, FillWin6uA.CSTL in HK |- *; dsred; first [ (clear - HK; tauto) | tauto ]);
    let Hp1 := fresh "Hp1" in
    assert (Hp1 : cells s6u_segs (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) PV 2 2 ws (arr_get (ds_prev s)))
      by (apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hprev);
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell s6u_segs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hp1
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
    assert (HRI2 : SRI (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                          (Z_to_le_bytes 2 (arr_get (ds_head s) X))) s2);
    [ eapply (SRI_updPV _ _ s1 _ HRI1 HK1);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; subst s1; dsred; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta; subst s1; dsred;
        subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (L1SD : l1_fin_mark (m, s, str, regs, n)) by exact I ]
  end end.
Local Ltac sd_fin_b :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?m, ?s, ?str, ?regs, ?n), X := _ : Z, Y := _ : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : SetDict6uA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6uA.SC _ ?s, I11 : getr _ 11 = zw ?str,
    I13 : getr ?regs 13 = zw ?n,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI2 : SetDict6uA.SRI _ _ _ _ _ _ _ _ s2 |- _ =>
    let HK2 := fresh "HK2" in clear L1SD;
    assert (HK2 : SC s2) by (subst s2 s1; unfold SetDict6uA.SC, FillWin6uA.CSTL in HK |- *; dsred; rewrite ?arr_len_set; first [ (clear - HK; tauto) | tauto ]);
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells s6u_segs (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                       (Z_to_le_bytes 2 (arr_get (ds_head s) X))) HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
        apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hhead
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell s6u_segs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI3 := fresh "HRI3" in let HK3 := fresh "HK3" in
        assert (HRI3 : SRI (wbytes (wbytes (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 X)) (zw (PV + Y * 2 ^ 1))
                                       (Z_to_le_bytes 2 (arr_get (ds_head s) X))) (zw (HD + X * 2 ^ 1))
                                (Z_to_le_bytes 2 (wrap16 str))) s3);
        [ eapply (SRI_updHD _ _ s2 _ HRI2 HK2);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; subst s2 s1; dsred; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta; subst s2 s1; dsred;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (L1SD : l1_fin_mark (m, s, str, regs, n)) by exact I ] ]
  end end.
Local Ltac sd_fin_c :=
  lazymatch goal with
  | L1SD : l1_fin_mark (?m, ?s, ?str, ?regs, ?n), X := _ : Z, Y := _ : Z, s1 := _ : deflate_state, s2 := _ : deflate_state, s3 := _ : deflate_state,
    HRI : SetDict6uA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6uA.SC _ ?s, I11 : getr _ 11 = zw ?str,
    I13 : getr ?regs 13 = zw ?n,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _, HRI2 : SetDict6uA.SRI _ _ _ _ _ _ _ _ s2, HRI3 : SetDict6uA.SRI _ _ _ _ _ _ _ _ s3 |- _ =>
    let HK3 := fresh "HK3" in clear L1SD;
    assert (HK3 : SC s3) by (subst s3 s2 s1; unfold SetDict6uA.SC, FillWin6uA.CSTL in HK |- *; dsred; rewrite ?arr_len_set; first [ (clear - HK; tauto) | tauto ]);
          split; [exact HRI3|];
          split; [exact HK3|];
          let A := fresh "A" in
          split;
          [ eapply (IREGS_via regs R s s3 str n);
            [ unfold IREGS; repeat (split; [eassumption|]); eassumption
            | subst s3 s2 s1; dsred; reflexivity
            | fr_weak Hfr
            | symex_reg HR (11%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia
            | symex_reg HR (13%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia
            | symex_reg HR (15%bv : reg) as A; rewrite A; subst s3 s2 s1; dsred; fold X; reflexivity ]
          | split; [| fr_weak Hfr];
            unfold IINV; subst s3 s2 s1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ]
  end end.

Lemma is_step : forall regs m s str n,
  SRI m s -> SC s -> IREGS regs s str n -> IINV s str n -> 1 <= n ->
  let s3 := sd_next s str in
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x224)) : word) m s6u_rom)
                 (mkst R (if n =? 1 then ((waddr! (AddrU.f_deflateSetDictionary + 0x2d0)) : word)
                          else ((waddr! (AddrU.f_deflateSetDictionary + 0x224)) : word)) m' s6u_rom)
    /\ SRI m' s3 /\ SC s3 /\ IREGS R s3 (str + 1) (n - 1) /\ IINV s3 (str + 1) (n - 1)
    /\ (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
  intros regs m s str n HRI HK HIR HIV Hn s3. open_fw. open_ub HUB.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct HIR as (I8 & I2 & I21 & I22 & I10 & I11 & I12 & I13 & I14 & I15).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vsl & Vih & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW) as MW0.
  pose proof (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW) as MP0. pose proof (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW) as MH0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MW : mapped m W (2 * ws)) by (intros x Hx; apply Hgr, MW0, Hx).
  assert (MP : mapped m PV (2 * ws)) by (intros x Hx; apply Hgr, MP0, Hx).
  assert (MH : mapped m HD (2 * hs)) by (intros x Hx; apply Hgr, MH0, Hx).
  clear MS0 MW0 MP0 MH0.
  cellS Hz dsl_head C120. cellS Hz dsl_w_mask C88. cellS Hz dsl_prev C112. cellS Hz dsl_hash_mask C140.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells s6u_segs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells s6u_segs m HD 2 2 hs (pb (ds_head s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hhead). intros i Hi. symmetry. apply pb_get; [|rewrite Khl; exact Hi].
    intros j Hj. apply Hhb. rewrite <- Khl. exact Hj. }
  clear Hwin.
  pose proof (fun j (_ : 0 <= j < 2 * ws) => wb_range (ds_window s) j) as Hwr.
  pose proof (fun j (_ : 0 <= j < hs) => pb_range (ds_head s) j) as Hhr.
  set (F := fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))).
  set (X := Z.land (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s)).
  set (Y := Z.land str (ds_w_mask s)).
  pose proof (land_mask_range (Z.lxor (zaluw ALU_SLL (ds_ins_h s) (ds_hash_shift s)) (F 0%nat (str + 2))) (ds_hash_mask s) ltac:(lia)) as HX.
  fold X in HX.
  assert (HY : 0 <= Y <= ws - 1) by (subst Y; rewrite Vwm; apply land_mask_range; lia).
  pose proof (even_plus_shl1 HD X UHD2 ltac:(lia) ltac:(lia)) as EHX.
  pose proof (even_plus_shl1 PV Y UPV2 ltac:(lia) ltac:(lia)) as EPY.
  apart 1%nat 3%nat. apart 3%nat 4%nat.
  repeat match goal with H : _ \/ _ |- _ => apply hide in H end.
  apart 1%nat 4%nat.
  assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2))).
  { subst X F. cbn [fam]. rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia).
    apply update_hash_sllw; try reflexivity; lia. }
  subst s3. unfold sd_next. change (str + (MIN_MATCH - 1)) with (str + 2). rewrite <- EX.
  set (s1 := set_ins_h s X).
  set (s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) X))).
  set (s3 := set_head s2 (arr_set (ds_head s2) X (wrap16 str))).
  clear Hag Hrom.
  destruct (Z.eqb_spec n 1) as [N1|N1].
  - replace (n =? 1) with true by (symmetry; apply Z.eqb_eq; exact N1).
    run_open 60%nat [false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EApp1 0%nat (EAdd (EVar 41) (ELit 2))); RVal (EVar 45); RVal (EVar 36); RVal (EVar 46); RVal (EVar 35);
       RVal (EVar 47)]
      [(10, EVar 44); (11, EVar 41); (12, EVar 34); (13, EVar 42); (14, ESub (ELit 18446744073709551615) (EVar 34));
       (15, EVar 43)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65536); (44%nat, 32); (45%nat, 65536); (46%nat, 32768); (47%nat, 65536)]
      [str; n; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_w_mask s; pb (ds_head s) X]
      F. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try solve [rewrite I14; f_equal; lia].
    sd_fin_a. sd_fin_b. sd_fin_c.
  - replace (n =? 1) with false by (symmetry; apply Z.eqb_neq; exact N1).
    run_open 60%nat [false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EApp1 0%nat (EAdd (EVar 41) (ELit 2))); RVal (EVar 45); RVal (EVar 36); RVal (EVar 46); RVal (EVar 35);
       RVal (EVar 47)]
      [(10, EVar 44); (11, EVar 41); (12, EVar 34); (13, EVar 42); (14, ESub (ELit 18446744073709551615) (EVar 34));
       (15, EVar 43)]
      [(41%nat, 65537); (42%nat, 65537); (43%nat, 65536); (44%nat, 32); (45%nat, 65536); (46%nat, 32768); (47%nat, 65536)]
      [str; n; ds_ins_h s; ds_hash_shift s; ds_hash_mask s; ds_w_mask s; pb (ds_head s) X]
      F. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    all: try solve [rewrite I14; f_equal; lia].
    sd_fin_a. sd_fin_b. sd_fin_c.
Qed.

(** the whole insert loop: n passes from + 0x200 to + 0x2ac are Deflate.setdict_inner (Z.to_nat n) *)
Lemma setdict_inner_S : forall k s str n,
  setdict_inner (Datatypes.S k) s str n
  = if negb (n - 1 =? 0) then setdict_inner k (sd_next s str) (str + 1) (n - 1) else (sd_next s str, str + 1).
Proof using . intros k s str n. reflexivity. Qed.

Lemma is_loop : forall k regs m s str n,
  n = Z.of_nat k -> 1 <= n ->
  SRI m s -> SC s -> IREGS regs s str n -> IINV s str n ->
  exists R m', msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflateSetDictionary + 0x224)) : word) m s6u_rom)
                 (mkst R ((waddr! (AddrU.f_deflateSetDictionary + 0x2d0)) : word) m' s6u_rom)
    /\ SRI m' (fst (setdict_inner k s str n)) /\ SC (fst (setdict_inner k s str n))
    /\ snd (setdict_inner k s str n) = str + n
    /\ IREGS R (fst (setdict_inner k s str n)) (str + n) 0 /\ IINV (fst (setdict_inner k s str n)) (str + n) 0
    /\ (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg HUB PV2 ROM_local.
  induction k as [|k IH]; intros regs m s str n Hn H1 HRI HK HIR HIV; [lia|].
  destruct (is_step regs m s str n HRI HK HIR HIV H1) as (R1 & m1 & Hms1 & HRI1 & HK1 & HIR1 & HIV1 & Hfr1).
  rewrite setdict_inner_S.
  destruct (Z.eqb_spec n 1) as [N1|N1].
  - replace (n =? 1) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact N1).
    replace (n - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb fst snd].
    exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [lia|].
    replace (str + n) with (str + 1) by lia. replace 0 with (n - 1) by lia.
    split; [exact HIR1|]. split; [exact HIV1 | exact Hfr1].
  - replace (n =? 1) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact N1).
    replace (n - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    destruct (IH R1 m1 (sd_next s str) (str + 1) (n - 1) ltac:(lia) ltac:(lia) HRI1 HK1 HIR1 HIV1)
      as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
    replace (str + 1 + (n - 1)) with (str + n) in * by lia.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact Hstr2|]. split; [exact HIR2|]. split; [exact HIV2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End SDB.
End FXG.
