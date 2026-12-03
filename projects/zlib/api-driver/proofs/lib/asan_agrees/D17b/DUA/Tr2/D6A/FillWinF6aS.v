(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aS.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aS. *)
(*                            's D6A/FillWinF6aS replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, slide_hash's two loops (inlined; the
   twin of               's hl_step / hl_loop). Each pass checks the element's shadow byte (0 here), reads it, and
   stores m >= wsize ? m - wsize : 0, walking down from the top. Head: f + 0x2ac (a0 = a3 = the element, a2 = the count,
   out at f + 0x2f8); prev: f + 0x320 (a0 = a2 = the element, a3 = the count, out at f + 0x36c). *)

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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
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
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition hlPCA (hd : bool) : word :=
  if hd then ((waddr! (AddrA.f_fill_window + 0x2b4)) : word) else ((waddr! (AddrA.f_fill_window + 0x328)) : word).
(* zlib 1.4 (mmap-port           , the driver's 1.4 ASan image, fill_window [a1115]): the prev loop leaves by
   `       ` ([a1115]) to the slid store at f + 0x374 (hsA below); was f + 0x390 *)
Definition hlPCXA (hd : bool) : word :=
  if hd then ((waddr! (AddrA.f_fill_window + 0x300)) : word) else ((waddr! (AddrA.f_fill_window + 0x374)) : word).
(* the count's register and the second pointer register (a0 is the other) *)
Definition hlRN (hd : bool) : reg := if hd then (12%bv : reg) else (13%bv : reg).
Definition hlRP (hd : bool) : reg := if hd then (13%bv : reg) else (12%bv : reg).

(* slide_hash's element value at a given wsize (FillWin6aA.shv at the state's) *)
Definition shvw (ws m : Z) : Z := if m <? ws then 0 else m - ws.

(** the loops' store: (m < ws ? 0 : -1) & (m - ws) *)
Lemma slide_val_eqA : forall ws v, 0 <= v < 65536 -> 0 <= ws ->
  Z.land ((if v <? ws then 1 else 0) + -1) (v - ws) = shvw ws v.
Proof.
  intros ws v Hv Hws. unfold shvw. destruct (Z.ltb_spec v ws).
  - apply Z.land_0_l.
  - apply Z.land_m1_l.
Qed.

Section SlideLoop.
Variable ws : Z.
Hypothesis Hws : 512 <= ws <= 32768.
Variable B : Z.
Hypothesis HB : 2 <= B /\ B < 2 ^ 63.
Variable RNG : footprint.

Local Ltac hl_run pc dirs k a F pins :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6a_rom] =>
  symexF s6a_segs fwCA 16%nat dirs [RVal (ELit 0); RVal (EApp1 F (EVar 33))]
    pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 16)] NoRegions
    [B; k - 1; ws] NoVals (fam a a a a) F0'
    RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.

Local Ltac hl_fin :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    cbn [fam] in Hms;
    exists R; split; [exact Hms|];
    let A10 := fresh "A10" in let A12 := fresh "A12" in let A13 := fresh "A13" in
    symex_reg HR (10%bv : reg) as A10; symex_reg HR (12%bv : reg) as A12; symex_reg HR (13%bv : reg) as A13;
    split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|];
    split; [first [rewrite A13 | rewrite A12]; change (2 ^ 1) with 2; rewrite ?szwrap32_small by lia; f_equal; lia|];
    split; [first [rewrite A12 | rewrite A13]; rewrite ?szwrap32_small by lia; f_equal; lia|];
    fr_weak Hfr
  end.

Lemma hl_stepA : forall (hd : bool) regs m (g : Z -> Z) k n,
  cells s6a_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) -> n < 2 ^ 31 ->
  mapped m B (2 * n) -> shz0 s6a_segs m B (2 * n) -> amem_rng B (2 * n) ->
  rng RNG B (2 * n) -> rng RNG (B / 2 ^ 3 + 2147450880) ((B + 2 * n - 1) / 2 ^ 3 - B / 2 ^ 3 + 1) ->
  getr regs 10 = zw (B + 2 * k + -2) -> getr regs (hlRP hd) = zw (B + 2 * k + -2) -> getr regs (hlRN hd) = zw k ->
  getr regs 11 = zw ws -> getr regs 18 = zw 2147450880 ->
  1 <= k <= n ->
  exists R, mstepsF s6a_segs RNG (mkst regs (hlPCA hd) m s6a_rom)
              (mkst R (if k - 1 =? 0 then hlPCXA hd else hlPCA hd)
                    (wbytes m (zw (B + 2 * k + -2)) (Z_to_le_bytes 2 (shvw ws (g (k - 1))))) s6a_rom)
    /\ getr R 10 = zw (B + 2 * (k - 1) + -2) /\ getr R (hlRP hd) = zw (B + 2 * (k - 1) + -2)
    /\ getr R (hlRN hd) = zw (k - 1)
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros hd regs m g k n Hc Hg Hn Hmap Hsh Ham HRB HRBs H10 HP HN H11 H18 Hk.
  pose proof (Hg (k - 1) ltac:(lia)) as Hgk.
  assert (HF : pb (arr_init n g) (k - 1) = g (k - 1)).
  { unfold pb. rewrite arr_get_init. apply Z.mod_small. lia. }
  assert (Hrd : exists bs, rdn s6a_segs m (zw (B + (k - 1) * 2 ^ 1)) 2 = Some bs
                           /\ bytes_le_to_Z bs = pb (arr_init n g) (k - 1)).
  { eapply cell_read_at; [ replace (B + (k - 1) * 2 ^ 1) with (B + 2 * (k - 1)) by lia; exact (Hc (k - 1) ltac:(lia)) |].
    rewrite HF. change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_small by lia. reflexivity. }
  unfold mapped in Hmap. unfold amem_rng, SHB, HIGHMEM_LO in Ham.
  replace (B + 2 * k + -2) with (B + (k - 1) * 2 ^ 1) in H10, HP by lia.
  replace k with (k - 1 + 1) in HN at 1 by lia.
  replace (B + 2 * k + -2) with (B + (k - 1) * 2 ^ 1) by lia.
  replace (B + 2 * (k - 1) + -2) with (B + (k - 1) * 2 ^ 1 + -2) by lia.
  rewrite <- (slide_val_eqA ws (g (k - 1))) by lia. rewrite <- HF.
  destruct hd; cbn [hlPCA hlPCXA hlRP hlRN] in *; destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - hl_run ((waddr! (AddrA.f_fill_window + 0x2b4)) : word) [false; false] k (arr_init n g) 1%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EVar 33) (ELit 1));
       (11, EVar 34); (18, ELit 2147450880)].
    all: try solve [fwaF_close].
    hl_fin.
  - hl_run ((waddr! (AddrA.f_fill_window + 0x2b4)) : word) [false; true] k (arr_init n g) 1%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EVar 33) (ELit 1));
       (11, EVar 34); (18, ELit 2147450880)].
    all: try solve [fwaF_close].
    hl_fin.
  - hl_run ((waddr! (AddrA.f_fill_window + 0x328)) : word) [false; false] k (arr_init n g) 2%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EVar 33) (ELit 1));
       (11, EVar 34); (18, ELit 2147450880)].
    all: try solve [fwaF_close].
    hl_fin.
  - hl_run ((waddr! (AddrA.f_fill_window + 0x328)) : word) [false; true] k (arr_init n g) 2%nat
      [(10, EAdd (EVar 32) (EShl (EVar 33) 1)); (12, EAdd (EVar 32) (EShl (EVar 33) 1)); (13, EAdd (EVar 33) (ELit 1));
       (11, EVar 34); (18, ELit 2147450880)].
    all: try solve [fwaF_close].
    hl_fin.
Qed.

Lemma shvw_range : forall v, 0 <= v < 65536 -> 0 <= shvw ws v < 65536.
Proof. intros v Hv. unfold shvw. destruct (Z.ltb_spec v ws); lia. Qed.

(** the loop from count k down to 0: the first k elements replaced by shvw *)
Lemma hl_loopA : forall (hd : bool) cnt regs m (g : Z -> Z) k n,
  k = Z.of_nat cnt -> 1 <= k <= n -> n < 2 ^ 31 ->
  cells s6a_segs m B 2 2 n g -> (forall i, 0 <= i < n -> 0 <= g i < 65536) ->
  mapped m B (2 * n) -> shz0 s6a_segs m B (2 * n) -> amem_rng B (2 * n) ->
  rng RNG B (2 * n) -> rng RNG (B / 2 ^ 3 + 2147450880) ((B + 2 * n - 1) / 2 ^ 3 - B / 2 ^ 3 + 1) ->
  getr regs 10 = zw (B + 2 * k + -2) -> getr regs (hlRP hd) = zw (B + 2 * k + -2) -> getr regs (hlRN hd) = zw k ->
  getr regs 11 = zw ws -> getr regs 18 = zw 2147450880 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs (hlPCA hd) m s6a_rom) (mkst R (hlPCXA hd) m' s6a_rom)
    /\ cells s6a_segs m' B 2 2 n (fun i => if i <? k then shvw ws (g i) else g i)
    /\ agree_out [(B, 2 * n)] m m'
    /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r [10; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros hd. induction cnt as [|cnt IH]; intros regs m g k n Hk Hkr Hn Hc Hg Hmap Hsh Ham HRB HRBs H10 HP HN H11 H18;
    [lia|].
  destruct (hl_stepA hd regs m g k n Hc Hg Hn Hmap Hsh Ham HRB HRBs H10 HP HN H11 H18 Hkr)
    as (R1 & Hms1 & A10 & AP & AN & Hfr1).
  pose proof (shvw_range (g (k - 1)) (Hg (k - 1) ltac:(lia))) as Hsr.
  set (m1 := wbytes m (zw (B + 2 * k + -2)) (Z_to_le_bytes 2 (shvw ws (g (k - 1))))) in *.
  assert (Hc1 : cells s6a_segs m1 B 2 2 n (fun i => if i =? k - 1 then shvw ws (g (k - 1)) else g i)).
  { subst m1. replace (B + 2 * k + -2) with (B + 2 * (k - 1)) by lia. apply cells_write_cell; try lia. exact Hc. }
  assert (Hg1 : forall i, 0 <= i < n -> 0 <= (fun i => if i =? k - 1 then shvw ws (g (k - 1)) else g i) i < 65536).
  { intros i Hi. cbn beta. destruct (i =? k - 1); [lia | apply Hg; lia]. }
  assert (Hag1 : agree_out [(B, 2 * n)] m m1).
  { subst m1. apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [apply agree_out_refl|].
    apply sub_franges_here; cbn; lia. }
  assert (Hsh1 : shz0 s6a_segs m1 B (2 * n)).
  { eapply shz0_agree; [exact Hag1 | | exact Hsh].
    pose proof Ham as Ham'. unfold amem_rng, SHB, HIGHMEM_LO in Ham'. apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO in *. lia. }
  destruct (Z.eqb_spec (k - 1) 0) as [Kz|Knz].
  - exists R1, m1. split; [exact Hms1|]. split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc1). intros i Hi. cbn beta.
      destruct (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia;
      replace i with (k - 1) by lia; reflexivity. }
    split; [exact Hag1|]. split; [intros x Hx; apply wbytes_grows; exact Hx | exact Hfr1].
  - destruct (IH R1 m1 _ (k - 1) n ltac:(lia) ltac:(lia) Hn Hc1 Hg1
                 ltac:(apply mapped_wbytes; exact Hmap) Hsh1 Ham HRB HRBs
                 ltac:(rewrite A10; f_equal; lia) ltac:(rewrite AP; f_equal; lia) AN
                 ltac:(rewrite (Hfr1 11%bv eq_refl); exact H11)
                 ltac:(rewrite (Hfr1 18%bv eq_refl); exact H18))
      as (R2 & m' & Hms2 & Hc2 & Hag2 & Hgr2 & Hfr2).
    exists R2, m'. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split.
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc2). intros i Hi. cbn beta.
      destruct (Z.ltb_spec i (k - 1)), (Z.eqb_spec i (k - 1)), (Z.ltb_spec i k); subst; try reflexivity; try lia. }
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag2]|].
    split; [intros x Hx; apply Hgr2; apply wbytes_grows; exact Hx|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
Qed.

End SlideLoop.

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
Local Abbreviation LREGSC := (FillWin6aA.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation moreof := (FillWinF6aB.moreof ds).
Local Abbreviation slide_fields := (FillWin6aA.slide_fields ds).
Local Abbreviation SHW_RI := (FillWin6aA.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updHD := (FillWin6aA.RI_updHD mem S sp p zp ds ra regs0 ROM HFW PV2 ROM_local HLFimg).
Local Abbreviation RI_updPV := (FillWin6aA.RI_updPV mem S sp p zp ds ra regs0 ROM HFW HD2 ROM_local HLFimg).
Local Abbreviation h_slideA := (FillWinF6aB.h_slideA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM HLFimg).
Local Abbreviation slide_copyA :=
  (FillWinF6aB.slide_copyA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM AMEMCPY HLFimg).
Local Abbreviation sl2A := (FillWinF6aB.sl2A mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.

(** from the head loop's exit to the prev loop's start: a0 = a2 = prev + 2 ws - 2, a3 = ws *)
Lemma sl3A : forall regs m s,
  RI m s -> CSTL s -> FWX m -> LREGSA regs -> getr regs 11 = zw ws ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x300)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x328)) : word) m s6a_rom)
    /\ LREGSA R /\ getr R 10 = zw (PV + 2 * ws + -2) /\ getr R 12 = zw (PV + 2 * ws + -2) /\ getr R 13 = zw ws
    /\ getr R 11 = zw ws
    /\ (forall r : reg, reg_in r [10; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HK HX HL H11. open_fw.
  pose proof HUB as HUB'. destruct HUB' as [US8 US1 UST1 UST8 UHD2 UPV2 UINP].
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31).
  pose proof HRI as (Hz & _).
  pose proof (SHW_RI _ _ HRI) as (_ & _ & SSS & _). unfold dsl_SIZE in SSS.
  cellS Hz dsl_prev C112. unfold cell in C112.
  pose proof HX as HX'. unfold FillWin6aA.FWX, FillWin6aA.fx_list in HX'. cbn [FillWin6aA.slots] in HX'.
  destruct HX' as (X1 & X2 & X3 & _). unfold cell in X1, X2, X3.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in (LPA ++ [(11, EVar 39)]) in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 20%nat [false]
    [RVal (EShr (EAdd (EVar 32) (ELit 112)) 3); RVal (ELit 0); RVal (EVar 35)] pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537)] NoRegions
    [S; sp; W; PV; HD; strm; INP; ws; hs] NoVals (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
    RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x300)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [fwaF_close].
  fwa_unhide.
  exists R. split; [exact Hms|].
  split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (10%bv : reg) as A10. symex_reg HR (12%bv : reg) as A12. symex_reg HR (13%bv : reg) as A13.
  symex_reg HR (11%bv : reg) as A11.
  split; [rewrite A10; change (2 ^ 1) with 2; f_equal; lia|].
  split; [rewrite A12; change (2 ^ 1) with 2; f_equal; lia|].
  split; [rewrite A13; rewrite ?Z.mod_small by lia; f_equal; lia|].
  split; [rewrite A11; rewrite ?Z.mod_small by lia; f_equal; lia|].
  fr_weak Hfr.
Qed.

Local Abbreviation RI_slid := (FillWin6aA.RI_slid mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aA.FWX_write_other mem S sp p zp ds HFW).

(** zlib 1.4 (mmap-port           ): slide_hash's last store, slid = 1, f + 0x374 .. 0x390 of the driver's 1.4 ASan
    image: `ld a0,48(sp)` (S + 5960, FWL's slot -272), its shadow check (`lb a2,0(a1)`, `             `),
    `li a1,1`, `sw a1,0(a0)` *)
Lemma hsA : forall regs m s,
  RI m s -> CSTL s -> FWX m -> LREGSA regs ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x374)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x390)) : word) m' s6a_rom)
    /\ RI m' (set_slid s 1) /\ FWX m' /\ LREGSA R
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HK HX HL. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31).
  pose proof HRI as (Hz & _ & Hfl & _ & MS & _). unfold mapped, dsl_SIZE in MS.
  destruct Hfl as [Hfl1 _]. unfold FillWin6aA.fl_list1 in Hfl1. cbn [FillWin6aA.slots] in Hfl1.
  destruct Hfl1 as (_ & _ & _ & SL272 & _). unfold cell in SL272.
  pose proof (SHW_RI _ _ HRI) as (_ & _ & SSS & _). unfold dsl_SIZE in SSS.
  pose proof HAM as (AMS & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in AMS.
  apart_of HFW 0%nat 1%nat.
  pose proof (RI_slid m s 1 HRI HK) as Rs.
  clear HROM. fwa_hide.
  let pins := eval vm_compute in LPA in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 10%nat [false]
    [RVal (EAdd (EVar 32) (ELit 5960)); RVal (ELit 0)] pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)] NoRegions
    [S; sp] NoVals (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
    RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x374)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [fwaF_close].
  fwa_unhide.
  eexists R, _. split; [exact Hms|].
  split; [exact Rs|].
  split; [apply FWX_write_other; [exact HX | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia]|].
  split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity]|].
  fr_weak Hfr.
Qed.

(** more += wsize *)
Lemma hxA : forall regs m more,
  LREGSA regs -> getr regs 8 = zw more -> getr regs 22 = zw ws -> 0 <= more <= 2 * ws ->
  exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x390)) : word) m s6a_rom)
              (mkst R ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
    /\ LREGSA R /\ getr R 8 = zw (ws + more) /\ getr R 22 = zw ws
    /\ (forall r : reg, reg_in r [8]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m more HL H8 H22 Hm. open_fw.
  pose proof HL as ((P2 & P9 & P18 & P19 & P20 & P21 & P23 & P24 & P25 & P26 & P27) & P1 & P30 & P31).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  let pins := eval vm_compute in (LPA ++ [(8, EVar 34); (22, EVar 35)]) in
  fwf_ensure HF HFW; symexF_open s6a_segs fwCA 4%nat NoDirs NoReads pins
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 17); (35%nat, 32769)] NoRegions
    [S; sp; more; ws] NoVals (fam (ds_window ds) (ds_head ds) (ds_prev ds) (cs_input (ds_strm ds))) F0'
    RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x390)) : word) m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | |- accs_ok _ _ _ => idtac | _ => fwf_clear end.
  6: fo_acc. 5: fo_sok. 4: fo_fb. 3: fo_vb. 2: fo_pins. 1: fo_sc.
  all: try solve [fwaF_close].
  exists R. split; [exact Hms|].
  split; [eapply FillWin6aA.LREGSA_via; [exact HL | exact Hfr | reflexivity]|].
  symex_reg HR (8%bv : reg) as A8. rewrite ?szwrap32_small in A8 by lia.
  split; [rewrite A8; f_equal; lia|].
  split; [rewrite (Hfr 22%bv eq_refl); exact H22 | fr_weak Hfr].
Qed.

Definition slide_clobA : list reg := [1; 5; 6; 7; 8; 10; 11; 12; 13; 14; 15; 16; 17; 22; 28; 29; 30; 31]%bv.

(** the slide, from the loop head to the join with the no-slide path (U's slide_run) *)
Lemma slide_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs ->
  ws + (ws - 262) <= ds_strstart s ->
  let n := ds_strstart s + ds_lookahead s - ws in
  let s5 := slide_fields (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x394)) : word) m' s6a_rom)
    /\ RI m' (slide_hash s5) /\ CSTL (slide_hash s5) /\ FWX m' /\ LREGSA R
    /\ getr R 8 = zw (ws + moreof s) /\ getr R 22 = zw ws
    /\ (forall r : reg, reg_in r slide_clobA = false -> getr R r = getr regs r).
Proof.
  intros regs m s HRI HW HK HL Hsl n s5. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  pose proof (fwf_facts _ _ _ _ _ _ _ HFW HF)
    as (_ & _ & _ & _ & _ & FPV & FHD & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FPVd & FHDd & _).
  destruct (h_slideA regs m s HRI HW HK HL Hsl)
    as (R1 & m1 & Hms1 & HRI1 & HX1 & HL1 & A1 & A10 & A11 & A12 & A8 & A22 & Hfr1).
  destruct (slide_copyA R1 m1 s n HRI1 HW HK HX1 HL1 A1 A10 A11 A12 ltac:(lia))
    as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & Hfr2).
  set (s1 := set_window s (arr_blit (ds_window s) 0 (ds_window s) ws n)) in *.
  destruct (sl2A R2 m2 s1 HRI2 HK2 HX2 HL2 ltac:(rewrite (Hfr2 22%bv eq_refl); exact A22)
              ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia) ltac:(subst s1; dsred; lia))
    as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & B22 & B10 & B13 & B12 & B11 & Hfr3).
  fold s5 in HRI3, HK3.
  (* slide_hash's head loop *)
  pose proof HRI3 as (Hz3 & _ & _ & _ & _ & _ & _ & MH3 & _).
  destruct Hz3 as (_ & _ & _ & Hh3 & _). unfold dsl_headA in Hh3.
  pose proof HK3 as (_ & _ & Khl3 & _). rewrite Khl3 in Hh3.
  pose proof (SHW_RI _ _ HRI3) as (_ & _ & _ & _ & _ & SSH3 & _).
  pose proof HAM as (_ & _ & _ & AMH & _).
  assert (Hhb : forall i, 0 <= i < hs -> 0 <= arr_get (ds_head s5) i < 65536).
  { intros i Hi. replace (ds_head s5) with (ds_head s). apply (wf_hb _ _ _ HW). exact Hi.
    subst s5 s1. unfold FillWin6aA.slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL3 as ((_ & _ & Q18 & _) & _).
  destruct (hl_loopA ws Lws HD ltac:(lia) RNG true
              (Z.to_nat hs) R3 m3 (arr_get (ds_head s5)) hs hs ltac:(lia) ltac:(lia) ltac:(lia) Hh3 Hhb MH3 SSH3 AMH
              FHD FHDd B10 B13 B12 B11 Q18)
    as (R4 & m4 & Hms4 & Hc4 & Hag4 & Hgr4 & Hfr4).
  cbn [hlPCA hlPCXA] in Hms4.
  set (h' := slide_hash_loop (Z.to_nat hs) (ds_head s5) hs ws).
  assert (Hlh' : arr_len h' = hs) by (subst h'; rewrite slide_hash_loop_len; exact Khl3).
  assert (HRI4 : RI m4 (set_head s5 h')).
  { eapply (RI_updHD m3 m4 s5 h' HRI3 HK3 Hag4 Hgr4 Hlh').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc4). intros i Hi. cbn beta. subst h'.
    rewrite (slide_hash_loop_get (Z.to_nat hs) (ds_head s5) ws i hs) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i hs); cbn [andb]; try lia.
    exact (FillWin6aA.shv_shm mem S sp p zp ds HFW _ (Hhb i ltac:(lia))). }
  pose proof (FillWin6aA.CSTL_set_head ds s5 h' HK3 Hlh') as HK4.
  pose proof (FillWin6aA.LREGSA_via S sp _ _ _ HL3 Hfr4 eq_refl) as HL4.
  assert (HX4 : FWX m4).
  { apart_of HFW 0%nat 4%nat.
    eapply (FillWin6aA.FWX_agree S sp _ _ _ HX3 Hag4); [ | lia]. intros x Hx [Hin|[]]. lia. }
  (* to the prev loop *)
  destruct (sl3A R4 m4 (set_head s5 h') HRI4 HK4 HX4 HL4 ltac:(rewrite (Hfr4 11%bv eq_refl); exact B11))
    as (R5 & Hms5 & HL5 & C10 & C12 & C13 & C11 & Hfr5).
  pose proof HRI4 as (Hz4 & _ & _ & _ & _ & _ & MP4 & _).
  destruct Hz4 as (_ & _ & Hp4 & _). unfold dsl_prevA in Hp4. cbn [ds_prev set_head] in Hp4.
  pose proof HK3 as (_ & Kpl3 & _). rewrite Kpl3 in Hp4.
  pose proof (SHW_RI _ _ HRI4) as (_ & _ & _ & _ & SSP4 & _).
  pose proof HAM as (_ & _ & AMP & _).
  assert (Hpb : forall i, 0 <= i < ws -> 0 <= arr_get (ds_prev s5) i < 65536).
  { intros i Hi. replace (ds_prev s5) with (ds_prev s). apply (wf_pb _ _ _ HW). exact Hi.
    subst s5 s1. unfold FillWin6aA.slide_fields. destruct (_ <? _); reflexivity. }
  pose proof HL5 as ((_ & _ & Q18' & _) & _).
  destruct (hl_loopA ws Lws PV ltac:(lia) RNG false
              (Z.to_nat ws) R5 m4 (arr_get (ds_prev s5)) ws ws ltac:(lia) ltac:(lia) ltac:(lia) Hp4 Hpb MP4 SSP4 AMP
              FPV FPVd C10 C12 C13 C11 Q18')
    as (R6 & m6 & Hms6 & Hc6 & Hag6 & Hgr6 & Hfr6).
  cbn [hlPCA hlPCXA] in Hms6.
  set (pv' := slide_hash_loop (Z.to_nat ws) (ds_prev s5) ws ws).
  assert (Hlp' : arr_len pv' = ws) by (subst pv'; rewrite slide_hash_loop_len; exact Kpl3).
  assert (HRI6 : RI m6 (set_prev (set_head s5 h') pv')).
  { eapply (RI_updPV m4 m6 (set_head s5 h') pv' HRI4 HK4 Hag6 Hgr6 Hlp').
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc6). intros i Hi. cbn beta. subst pv'.
    rewrite (slide_hash_loop_get (Z.to_nat ws) (ds_prev s5) ws i ws) by lia.
    destruct (Z.leb_spec 0 i), (Z.ltb_spec i ws); cbn [andb]; try lia.
    exact (FillWin6aA.shv_shm mem S sp p zp ds HFW _ (Hpb i ltac:(lia))). }
  pose proof (FillWin6aA.LREGSA_via S sp _ _ _ HL5 Hfr6 eq_refl) as HL6.
  assert (HX6 : FWX m6).
  { apart_of HFW 0%nat 3%nat.
    eapply (FillWin6aA.FWX_agree S sp _ _ _ HX4 Hag6); [ | lia]. intros x Hx [Hin|[]]. lia. }
  (* 1.4: slid = 1 *)
  pose proof (FillWin6aA.CSTL_set_prev ds (set_head s5 h') pv' HK4 Hlp') as HK6.
  destruct (hsA R6 m6 (set_prev (set_head s5 h') pv') HRI6 HK6 HX6 HL6)
    as (R6s & m7 & Hms6s & HRI7 & HX7 & HL6s & Hfr6s).
  (* more += wsize *)
  destruct (hxA R6s m7 (moreof s) HL6s
              ltac:(rewrite (Hfr6s 8%bv eq_refl), (Hfr6 8%bv eq_refl), (Hfr5 8%bv eq_refl), (Hfr4 8%bv eq_refl),
                      (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact A8)
              ltac:(rewrite (Hfr6s 22%bv eq_refl), (Hfr6 22%bv eq_refl), (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl);
                      exact B22)
              ltac:(unfold FillWinF6aB.moreof; lia))
    as (R7 & Hms7 & HL7 & D8 & D22 & Hfr7).
  exists R7, m7.
  split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
    eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|]. eapply mstepsF_trans; [exact Hms6|].
    eapply mstepsF_trans; [exact Hms6s | exact Hms7]. }
  assert (Es : slide_hash s5 = set_slid (set_prev (set_head s5 h') pv') 1).
  { unfold slide_hash. subst h' pv'.
    replace (ds_w_size s5) with ws by (symmetry; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    replace (ds_hash_size s5) with hs by (symmetry; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HK3))))))).
    reflexivity. }
  rewrite Es. split; [exact HRI7|]. split; [apply FillWin6aA.CSTL_slid; exact HK6|].
  split; [exact HX7|]. split; [exact HL7|]. split; [exact D8|]. split; [exact D22|].
  intros r Hr.
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6s r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
