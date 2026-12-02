(*         (ZD2_P, deflateSetDictionary,           ): part B, the insert loop on the dsl plain image
   (deflateSetDictionary + 0x1e8 .. + 0x238): one pass of `do { UPDATE_HASH(ins_h, window[str + 2]); prev[str & w_mask]
   = head[ins_h]; head[ins_h] = str; str++; } while (str != end)` is Deflate.setdict_inner's step, over SetDict6pA's SRI.
   The P twin of               , rewritten for P's code: the fields stay in registers across the loop, the counter is
   str against end = strstart + lookahead - 2, and the stores come in the order prev, head, ins_h. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p FillWin6Ap SetDict6pA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Definition hidden (P : Prop) : Prop := P.
Lemma hide : forall P : Prop, P -> hidden P. Proof using . intros P H; exact H. Qed.

(** one pass of the loop's body (Deflate.setdict_inner's step) *)
Definition sd_next (s : deflate_state) (str : Z) : deflate_state :=
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  let s1 := set_ins_h s h in
  let s2 := set_prev s1 (arr_set (ds_prev s1) (Z.land str (ds_w_mask s1)) (arr_get (ds_head s1) h)) in
  set_head s2 (arr_set (ds_head s2) h (wrap16 str)).

(** the same state, its setters in P's store order (prev, head, ins_h) *)
Lemma sd_next_ord : forall s str,
  sd_next s str =
  let h := update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + (MIN_MATCH - 1))) in
  set_ins_h (set_head (set_prev s (arr_set (ds_prev s) (Z.land str (ds_w_mask s)) (arr_get (ds_head s) h)))
                      (arr_set (ds_head s) h (wrap16 str))) h.
Proof using . intros s str. reflexivity. Qed.

Section SDB.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Hypothesis HFW : fw_pre DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc 192 mem S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis ROM_local : rom_local6p ROM.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6Ap.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6P_LO <= x < IMG6P_HI -> False.
Local Abbreviation SRI := (SetDict6pA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6pA.SC ds).
Local Abbreviation SRI_ins_h := (SetDict6pA.SRI_ins_h mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation SRI_updPV := (SetDict6pA.SRI_updPV mem S sp p zp ds ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation SRI_updHD := (SetDict6pA.SRI_updHD mem S sp p zp ds ROM HFW PV2 ROM_local HLFimg).

Local Ltac open_fw := open_fwpre HFW.
Local Ltac apart i j := apart_of HFW i j.

(** the walk's configuration: deflateSetDictionary's loop pcs *)
Definition sdC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 256)] [] [EVar 1%nat]
      [(addr! (AddrP.f_deflateSetDictionary + 0x16c)); (addr! (AddrP.f_deflateSetDictionary + 0x194));
       (addr! (AddrP.f_deflateSetDictionary + 0x1e4)); (addr! (AddrP.f_deflateSetDictionary + 0x1fc));
       AddrP.f_fill_window] [].

(** the registers the loops keep: s0 = the state, sp, s6 = 2 (MIN_MATCH - 1)
    (zlib 1.4's image: one register up from 1.3.1's s5; s5 now holds strm, s4 = &s->insert) *)
Definition SP : list (Z * expr) := [(8, EVar 32); (2, EVar 33); (22, ELit 2)].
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

Local Ltac run fuel dirs rds pinsx vbx pvx F1 :=
  let pins := eval vm_compute in (SP ++ pinsx) in
  let vb := eval vm_compute in (SB ++ vbx) in
  let pv := constr:(S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  unfold mapped, dsl_SIZE, zsl_SIZE in *;
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs sdC fuel dirs rds pins vb NoRegions pv NoVals F1 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => try sc_close
  end.

(** the loop's registers: s0 = S, s6 = 2, a6 = window, a7 = prev, t0 = head, a0 = end, a1 = hash_mask,
    a3 = hash_shift, a2 = str, a5 = w_mask, a4 = ins_h *)
Definition IREGS (regs : bvmap 5 word) (s : deflate_state) (str e : Z) : Prop :=
  getr regs 8 = zw S /\ getr regs 2 = zw sp /\ getr regs 22 = zw 2
  /\ getr regs 16 = zw W /\ getr regs 17 = zw PV /\ getr regs 5 = zw HD
  /\ getr regs 10 = zw e /\ getr regs 11 = zw (ds_hash_mask s) /\ getr regs 13 = zw (ds_hash_shift s)
  /\ getr regs 12 = zw str /\ getr regs 15 = zw (ds_w_mask s) /\ getr regs 14 = zw (ds_ins_h s).

(** what the loop needs of the state: hash_shift / masks, the window index in range, every array entry in range *)
Definition IINV (s : deflate_state) (str e : Z) : Prop :=
  0 <= ds_hash_shift s < 32 /\ ds_hash_mask s = hs - 1 /\ ds_w_mask s = ws - 1
  /\ 0 <= str <= e /\ e + 1 < 2 * ws /\ 0 <= ds_ins_h s < 2 ^ 16
  /\ (forall i, 0 <= i < 2 * ws -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ (forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s) i < 65536).

Definition is_clob : list reg := [6; 7; 12; 14; 28]%bv.

Lemma IREGS_via : forall regs R s s' str e str',
  IREGS regs s str e -> ds_hash_shift s' = ds_hash_shift s -> ds_hash_mask s' = ds_hash_mask s ->
  ds_w_mask s' = ds_w_mask s ->
  (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r) ->
  getr R 12 = zw str' -> getr R 14 = zw (ds_ins_h s') ->
  IREGS R s' str' e.
Proof using .
  intros regs R s s' str e str' (A8 & A2 & A21 & A16 & A17 & A5 & A10 & A11 & A13 & A12 & A15 & A14) Esh Ehm Ewm Hfr
    B12 B14.
  unfold IREGS. rewrite Esh, Ehm, Ewm.
  split; [rewrite (Hfr 8%bv eq_refl); exact A8|]. split; [rewrite (Hfr 2%bv eq_refl); exact A2|].
  split; [rewrite (Hfr 22%bv eq_refl); exact A21|]. split; [rewrite (Hfr 16%bv eq_refl); exact A16|].
  split; [rewrite (Hfr 17%bv eq_refl); exact A17|]. split; [rewrite (Hfr 5%bv eq_refl); exact A5|].
  split; [rewrite (Hfr 10%bv eq_refl); exact A10|]. split; [rewrite (Hfr 11%bv eq_refl); exact A11|].
  split; [rewrite (Hfr 13%bv eq_refl); exact A13|]. split; [exact B12|].
  split; [rewrite (Hfr 15%bv eq_refl); exact A15 | exact B14].
Qed.

(* after the body's run: the three stores (prev[str & w_mask], head[ins_h], ins_h) as SRI updates, then the loop's
   registers and invariant one pass later *)
Local Ltac sd_fin :=
  lazymatch goal with
  | X := _ : Z, Y := _ : Z, t1 := _ : deflate_state, t2 := _ : deflate_state,
    HRI : SetDict6pA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6pA.SC _ _, I12 : getr ?regs 12 = zw ?str,
    I10 : getr _ 10 = zw ?e,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    eexists R, _; split; [exact Hms|];
    repeat match goal with H : hidden _ |- _ => unfold hidden in H end;
    fold X; fold Y;
    rewrite (Z_to_le_bytes_eqm 2 (szwrap 16 (pb (ds_head s) X)) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite szwrap_eqm by lia;
          change (2 ^ 16) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    (* prev[Y] = head[X] *)
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell DPImg.psegs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hprev
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    assert (HRI1 : SRI (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X))) t1);
    [ eapply (SRI_updPV _ _ s _ HRI HK);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta;
        subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | assert (HK1 : SC t1) by (apply SetDict6pA.SC_set_prev; [exact HK | rewrite arr_len_set; exact Kpl]);
      (* head[X] = str *)
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells DPImg.psegs (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                      HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hhead
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell DPImg.psegs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
        assert (HRI2 : SRI (wbytes (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                              (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) t2);
        [ eapply (SRI_updHD _ _ t1 _ HRI1 HK1);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK2 : SC t2) by (apply SetDict6pA.SC_set_head; [exact HK1 | rewrite arr_len_set; exact Khl]);
          (* ins_h = X *)
          split; [exact (SRI_ins_h _ t2 X HRI2 HK2)|];
          split; [exact (SetDict6pA.SC_ins_h ds t2 X HK2)|];
          let A := fresh "A" in
          split;
          [ eapply (IREGS_via regs R s _ str e);
            [ unfold IREGS; repeat (split; [eassumption|]); eassumption
            | reflexivity | reflexivity | reflexivity
            | fr_weak Hfr
            | symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia
            | symex_reg HR (14%bv : reg) as A; rewrite A; fold X; reflexivity ]
          | split; [| fr_weak Hfr];
            unfold IINV; subst t2 t1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ] ]
  end end.

(*                           (proof only; credit               ): sd_fin as two sentences, sd_finA (to HRI1, the prev
   write's SRI) and sd_finB (the rest): one sentence was 2.26 / 2.10 s *)
Local Ltac sd_finA :=
  lazymatch goal with
  | X := _ : Z, Y := _ : Z, t1 := _ : deflate_state, t2 := _ : deflate_state,
    HRI : SetDict6pA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6pA.SC _ _, I12 : getr ?regs 12 = zw ?str,
    I10 : getr _ 10 = zw ?e,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    eexists R, _; split; [exact Hms|];
    repeat match goal with H : hidden _ |- _ => unfold hidden in H end;
    fold X; fold Y;
    rewrite (Z_to_le_bytes_eqm 2 (szwrap 16 (pb (ds_head s) X)) (arr_get (ds_head s) X))
      by (unfold pb; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite szwrap_eqm by lia;
          change (2 ^ 16) with 65536; rewrite !Z.mod_mod by lia; reflexivity);
    rewrite (Z_to_le_bytes_eqm 2 str (wrap16 str))
      by (rewrite wrap16_mod; change (2 ^ (8 * Z.of_nat 2)) with (2 ^ 16); rewrite Z.mod_mod by lia; reflexivity);
    (* prev[Y] = head[X] *)
    let Hp2 := fresh "Hp2" in
    pose proof (cells_write_cell DPImg.psegs _ PV 2 2 ws (arr_get (ds_prev s)) Y (arr_get (ds_head s) X) Hprev
                  ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hp2;
    replace (PV + 2 * Y) with (PV + Y * 2 ^ 1) in Hp2 by lia;
    let HRI1 := fresh "HRI1" in let HK1 := fresh "HK1" in
    assert (HRI1 : SRI (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X))) t1);
    [ eapply (SRI_updPV _ _ s _ HRI HK);
      [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
      | intros x Hx; apply wbytes_grows; exact Hx
      | rewrite arr_len_set; exact Kpl
      | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hp2); intros i Hi; cbn beta;
        subst Y; rewrite arr_get_set; unfold arr_inb; rewrite Kpl;
        destruct (Z.eqb_spec (Z.land str (ds_w_mask s)) i), (Z.eqb_spec i (Z.land str (ds_w_mask s))),
                 (Z.leb_spec 0 (Z.land str (ds_w_mask s))), (Z.ltb_spec (Z.land str (ds_w_mask s)) ws);
          cbn [andb]; try reflexivity; lia ]
    | idtac ]
  end end.
Local Ltac sd_finB :=
  lazymatch goal with
  | X := _ : Z, Y := _ : Z, t1 := _ : deflate_state, t2 := _ : deflate_state,
    HRI : SetDict6pA.SRI _ _ _ _ _ _ _ ?m ?s, HK : SetDict6pA.SC _ _, I12 : getr ?regs 12 = zw ?str,
    I10 : getr _ 10 = zw ?e,
    Hprev : cells _ ?m _ 2 2 _ (arr_get (ds_prev _)), Hhead : cells _ ?m _ 2 2 _ (arr_get (ds_head _)),
    Kpl : arr_len (ds_prev _) = _, Khl : arr_len (ds_head _) = _,
    Hhb : forall i, _ -> 0 <= arr_get (ds_head _) i < 65536, Hpb : forall i, _ -> 0 <= arr_get (ds_prev _) i < 65536
    |- _ =>
  lazymatch goal with
  | R : bvmap 5 word, HR : regs_ok _ _ _, Hfr : forall r, _ -> getr _ r = getr _ r, Hms : msteps _ _ _ |- _ =>
    lazymatch goal with HRI1 : SetDict6pA.SRI _ _ _ _ _ _ _ (wbytes _ _ _) _ |- _ =>
    let HK1 := fresh "HK1" in
    assert (HK1 : SC t1) by (apply SetDict6pA.SC_set_prev; [exact HK | rewrite arr_len_set; exact Kpl]);
      (* head[X] = str *)
      let Hh2 := fresh "Hh2" in
      assert (Hh2 : cells DPImg.psegs (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                      HD 2 2 hs (arr_get (ds_head s)));
      [ apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact Hhead
      | let Hh3 := fresh "Hh3" in
        pose proof (cells_write_cell DPImg.psegs _ HD 2 2 hs (arr_get (ds_head s)) X (wrap16 str) Hh2
                      ltac:(cbn; lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hh3;
        replace (HD + 2 * X) with (HD + X * 2 ^ 1) in Hh3 by lia;
        let HRI2 := fresh "HRI2" in let HK2 := fresh "HK2" in
        assert (HRI2 : SRI (wbytes (wbytes m (zw (PV + Y * 2 ^ 1)) (Z_to_le_bytes 2 (arr_get (ds_head s) X)))
                              (zw (HD + X * 2 ^ 1)) (Z_to_le_bytes 2 (wrap16 str))) t2);
        [ eapply (SRI_updHD _ _ t1 _ HRI1 HK1);
          [ apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl | apply sub_franges_here; cbn; lia]
          | intros x Hx; apply wbytes_grows; exact Hx
          | rewrite arr_len_set; exact Khl
          | refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hh3); intros i Hi; cbn beta;
            rewrite arr_get_set; unfold arr_inb; rewrite Khl;
            destruct (Z.eqb_spec X i), (Z.eqb_spec i X), (Z.leb_spec 0 X), (Z.ltb_spec X hs);
              cbn [andb]; try reflexivity; lia ]
        | assert (HK2 : SC t2) by (apply SetDict6pA.SC_set_head; [exact HK1 | rewrite arr_len_set; exact Khl]);
          (* ins_h = X *)
          split; [exact (SRI_ins_h _ t2 X HRI2 HK2)|];
          split; [exact (SetDict6pA.SC_ins_h ds t2 X HK2)|];
          let A := fresh "A" in
          split;
          [ eapply (IREGS_via regs R s _ str e);
            [ unfold IREGS; repeat (split; [eassumption|]); eassumption
            | reflexivity | reflexivity | reflexivity
            | fr_weak Hfr
            | symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?szwrap32_small by lia; f_equal; lia
            | symex_reg HR (14%bv : reg) as A; rewrite A; fold X; reflexivity ]
          | split; [| fr_weak Hfr];
            unfold IINV; subst t2 t1; dsred;
            repeat match goal with |- _ /\ _ => split end; try lia;
            first
              [ assumption
              | let i := fresh "i" in let Hi := fresh "Hi" in
                intros i Hi; rewrite arr_get_set;
                destruct (_ && _);
                [ first [ apply Hhb; lia | pose proof (wrap16_range str); lia ]
                | first [ apply Hpb; exact Hi | apply Hhb; exact Hi ] ] ] ] ] ]
    end
  end end.

Lemma is_step : forall regs m s str e,
  SRI m s -> SC s -> IREGS regs s str e -> IINV s str e -> str < e ->
  let s3 := sd_next s str in
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x194)) : word) m s6p_rom)
                 (mkst R (if str + 1 =? e then ((waddr! (AddrP.f_deflateSetDictionary + 0x1e4)) : word)
                          else ((waddr! (AddrP.f_deflateSetDictionary + 0x194)) : word)) m' s6p_rom)
    /\ SRI m' s3 /\ SC s3 /\ IREGS R s3 (str + 1) e /\ IINV s3 (str + 1) e
    /\ (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  intros regs m s str e HRI HK HIR HIV Hlt s3. open_fw.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  destruct HIR as (I8 & I2 & I21 & I16 & I17 & I5 & I10 & I11 & I13 & I12 & I15 & I14).
  pose proof HIV as (Vsh & Vhm & Vwm & Vstr & Vsl & Vih & Hwb & Hpb & Hhb).
  pose proof HRI as (Hz & Hag & Hgr & Hrom).
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0. pose proof (fp_mapW _ _ _ _ _ _ _ _ _ _ _ HFW) as MW0.
  pose proof (fp_mapP _ _ _ _ _ _ _ _ _ _ _ HFW) as MP0. pose proof (fp_mapH _ _ _ _ _ _ _ _ _ _ _ HFW) as MH0.
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx).
  assert (MW : mapped m W (2 * ws)) by (intros x Hx; apply Hgr, MW0, Hx).
  assert (MP : mapped m PV (2 * ws)) by (intros x Hx; apply Hgr, MP0, Hx).
  assert (MH : mapped m HD (2 * hs)) by (intros x Hx; apply Hgr, MH0, Hx).
  clear MS0 MW0 MP0 MH0.
  pose proof Hz as (_ & Hwin & Hprev & Hhead & _).
  unfold dsl_windowA in Hwin. rewrite Kwl in Hwin. unfold dsl_prevA in Hprev. rewrite Kpl in Hprev.
  unfold dsl_headA in Hhead. rewrite Khl in Hhead.
  assert (Hcw : cells DPImg.psegs m W 1 1 (2 * ws) (wb (ds_window s))).
  { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hwin). intros i Hi. symmetry. apply wb_get; [|rewrite Kwl; exact Hi].
    intros j Hj. apply Hwb. rewrite <- Kwl. exact Hj. }
  assert (Hch : cells DPImg.psegs m HD 2 2 hs (pb (ds_head s))).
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
  apart 1%nat 3%nat. apart 3%nat 4%nat. apart 1%nat 4%nat.
  repeat match goal with H : _ \/ _ |- _ => apply hide in H end.
  assert (EX : X = update_hash s (ds_ins_h s) (arr_get (ds_window s) (str + 2))).
  { subst X F. cbn [fam]. rewrite (wb_get (ds_window s) ltac:(intros j Hj; apply Hwb; rewrite <- Kwl; exact Hj)) by (rewrite Kwl; lia).
    apply update_hash_sllw; try reflexivity; lia. }
  subst s3. rewrite sd_next_ord. cbv zeta. change (str + (MIN_MATCH - 1)) with (str + 2). rewrite <- EX.
  set (t1 := set_prev s (arr_set (ds_prev s) Y (arr_get (ds_head s) X))).
  set (t2 := set_head t1 (arr_set (ds_head s) X (wrap16 str))).
  clear Hag Hrom.
  destruct (Z.eqb_spec (str + 1) e) as [N1|N1].
  - run 40%nat [false]
      [RVal (EApp1 0%nat (EAdd (EVar 44) (ELit 2))); RVal (EVar 47)]
      [(16, EVar 34); (17, EVar 35); (5, EVar 36); (10, EVar 41); (11, EVar 42); (13, EVar 43); (12, EVar 44);
       (15, EVar 45); (14, EVar 46)]
      [(41%nat, 65537); (42%nat, 65536); (43%nat, 32); (44%nat, 65537); (45%nat, 32768); (46%nat, 65536);
       (47%nat, 65536)]
      [e; ds_hash_mask s; ds_hash_shift s; str; ds_w_mask s; ds_ins_h s; pb (ds_head s) X]
      F.
    sd_finA.
    sd_finB.
  - run 40%nat [true]
      [RVal (EApp1 0%nat (EAdd (EVar 44) (ELit 2))); RVal (EVar 47)]
      [(16, EVar 34); (17, EVar 35); (5, EVar 36); (10, EVar 41); (11, EVar 42); (13, EVar 43); (12, EVar 44);
       (15, EVar 45); (14, EVar 46)]
      [(41%nat, 65537); (42%nat, 65536); (43%nat, 32); (44%nat, 65537); (45%nat, 32768); (46%nat, 65536);
       (47%nat, 65536)]
      [e; ds_hash_mask s; ds_hash_shift s; str; ds_w_mask s; ds_ins_h s; pb (ds_head s) X]
      F.
    sd_finA.
    sd_finB.
Qed.

(** the whole insert loop: e - str passes from + 0x1e8 to + 0x238 are Deflate.setdict_inner *)
Lemma setdict_inner_S : forall k s str n,
  setdict_inner (Datatypes.S k) s str n
  = if negb (n - 1 =? 0) then setdict_inner k (sd_next s str) (str + 1) (n - 1) else (sd_next s str, str + 1).
Proof using . intros k s str n. reflexivity. Qed.

Lemma is_loop : forall k regs m s str e,
  e - str = Z.of_nat k -> str < e ->
  SRI m s -> SC s -> IREGS regs s str e -> IINV s str e ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflateSetDictionary + 0x194)) : word) m s6p_rom)
                 (mkst R ((waddr! (AddrP.f_deflateSetDictionary + 0x1e4)) : word) m' s6p_rom)
    /\ SRI m' (fst (setdict_inner k s str (e - str))) /\ SC (fst (setdict_inner k s str (e - str)))
    /\ snd (setdict_inner k s str (e - str)) = e
    /\ IREGS R (fst (setdict_inner k s str (e - str))) e e /\ IINV (fst (setdict_inner k s str (e - str))) e e
    /\ (forall r : reg, reg_in r is_clob = false -> getr R r = getr regs r).
Proof using HD2 HFW HLFimg PV2 ROM_local.
  induction k as [|k IH]; intros regs m s str e Hn H1 HRI HK HIR HIV; [lia|].
  destruct (is_step regs m s str e HRI HK HIR HIV H1) as (R1 & m1 & Hms1 & HRI1 & HK1 & HIR1 & HIV1 & Hfr1).
  rewrite setdict_inner_S.
  destruct (Z.eqb_spec (str + 1) e) as [N1|N1].
  - replace (str + 1 =? e) with true in Hms1 by (symmetry; apply Z.eqb_eq; exact N1).
    replace (e - str - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb fst snd].
    rewrite N1 in HIR1, HIV1.
    exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact N1|].
    split; [exact HIR1|]. split; [exact HIV1 | exact Hfr1].
  - replace (str + 1 =? e) with false in Hms1 by (symmetry; apply Z.eqb_neq; exact N1).
    replace (e - str - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    destruct (IH R1 m1 (sd_next s str) (str + 1) e ltac:(lia) ltac:(lia) HRI1 HK1 HIR1 HIV1)
      as (R2 & m2 & Hms2 & HRI2 & HK2 & Hstr2 & HIR2 & HIV2 & Hfr2).
    replace (e - (str + 1)) with (e - str - 1) in * by lia.
    exists R2, m2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact Hstr2|]. split; [exact HIR2|]. split; [exact HIV2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End SDB.
End FXG.
