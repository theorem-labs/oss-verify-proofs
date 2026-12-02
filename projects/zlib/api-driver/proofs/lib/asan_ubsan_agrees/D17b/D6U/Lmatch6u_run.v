                                                  
(*                SPEED edition (             ,           ) of D17b/D6U/Lmatch6u_run.v md5                                  (              INDEX l.23): proof-only (    ): text-local symex_open / ob_* / prun_open / prun_main (prologue_step's four runs, one bullet each), body_step's and next_step's runs one per sentence, LINV_init's cell sweep one goal per sentence (cw_sweep), and cmp_round's Qed halved by ONE new lemma cmp_round_hi (its tail runs); statements, Proof using lines and imports unchanged. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local per     ;               for                every Section proof pinned by its suggested Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Record svals : Type := SV { v1 : Z; v8 : Z; v9 : Z; v18 : Z; v19 : Z; v20 : Z; v21 : Z; v22 : Z;
                            v23 : Z; v24 : Z; v25 : Z; v26 : Z; v27 : Z }.

(* [comment removed for export] *)
Lemma lm_limit_eq : forall st ws, 0 <= st < 2 ^ 31 -> 262 <= ws < 2 ^ 31 ->
  Z.land (szwrap 32 ((if st <? (szwrap 32 (st - ws + 262)) mod 2 ^ 64 then 1 else 0) + -1))
         (szwrap 32 (st - ws + 262))
  = (if ws - 262 <? st then st - (ws - 262) else 0).
Proof using .
  intros st ws Hst Hws.
  rewrite (szwrap32_small (st - ws + 262)) by lia.
  destruct (Z.ltb_spec (ws - 262) st) as [C|C].
  - rewrite (Z.mod_small (st - ws + 262)) by lia.
    destruct (Z.ltb_spec st (st - ws + 262)); [lia|].
    rewrite szwrap32_small by lia. rewrite Z.land_m1_l. lia.
  - destruct (Z.eq_dec (st - ws + 262) 0) as [E|E].
    + rewrite E. apply Z.land_0_r.
    + rewrite zmod64_neg by lia.
      destruct (Z.ltb_spec st (st - ws + 262 + 2 ^ 64)); [|lia].
      rewrite szwrap32_small by lia. apply Z.land_0_l.
Qed.

Lemma lm_chain_eq : forall mc pl good, 0 <= mc < 2 ^ 31 ->
  zaluw ALU_SRL mc (Z.lxor (if pl <? good then 1 else 0) 1 * 2 ^ 1)
  = (if good <=? pl then Z.shiftr mc 2 else mc).
Proof using .
  intros mc pl good Hmc.
  destruct (Z.ltb_spec pl good); destruct (Z.leb_spec good pl); try lia.
  - change (Z.lxor 1 1 * 2 ^ 1) with 0. rewrite zaluw_srl_small by lia. apply Z.div_1_r.
  - change (Z.lxor 0 1 * 2 ^ 1) with 2. rewrite zaluw_srl_small by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma mod8_pos_ge : forall a, 0 < a -> a mod 8 = 0 -> 8 <= a.
Proof using . intros a Ha Hm. pose proof (Z.div_mod a 8 ltac:(lia)). assert (0 < a / 8) by lia. lia. Qed.

(* [comment removed for export] *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* [comment removed for export] *)
End FXG.
Ltac zw_ifs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end.
Ltac zw_solve := first [ reflexivity | assumption | f_equal; first [lia | zw_ifs; lia] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac szw_small :=
  repeat match goal with
  | |- context [szwrap 32 ?a] =>
      lazymatch a with context [szwrap _ _] => fail | _ => rewrite (szwrap32_small a) by lia end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
(* [comment removed for export] *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).

Hypothesis Hret : ret_ok ra.
Hypothesis Hsc : ds6u_scalars mem S p ds.
Hypothesis Hwin : ds6u_windowA mem p ds.
Hypothesis Hprev : ds6u_prevA mem p ds.
Hypothesis Hwb : forall i, 0 <= i < WL -> 0 <= arr_get w i < 256.
Hypothesis Hpb : forall i, 0 <= i < PL -> 0 <= arr_get pv i < 65536.
(* [comment removed for export] *)
Hypothesis HS : 0 <= S /\ S + ds6u_SIZE <= 2 ^ 63.
Hypothesis HW : 0 < W /\ W + WL <= 2 ^ 63.          (* [comment removed for export] *)
Hypothesis HPV : 0 < PV /\ PV + 2 * PL <= 2 ^ 63.    (* [comment removed for export] *)
Hypothesis HS8 : S mod 8 = 0.                         (* [comment removed for export] *)
Hypothesis HPV2 : PV mod 2 = 0.                       (* [comment removed for export] *)
Hypothesis Hsp : 112 <= sp /\ sp <= 2 ^ 63.
Hypothesis Hdisj_spS : sp <= S \/ S + ds6u_SIZE <= sp - 112.
Hypothesis Hdisj_spW : sp <= W \/ W + WL <= sp - 112.
Hypothesis Hdisj_spP : sp <= PV \/ PV + 2 * PL <= sp - 112.
Hypothesis Hdisj_SW : S + ds6u_SIZE <= W \/ W + WL <= S.
Hypothesis Hdisj_SP : S + ds6u_SIZE <= PV \/ PV + 2 * PL <= S.
Hypothesis Hmap_sp : mapped mem (sp - 112) 112.
Hypothesis Hmap_S : mapped mem S ds6u_SIZE.
(* [comment removed for export] *)
Hypothesis Hstr : 0 <= strstart /\ strstart + 258 < WL /\ WL <= 2 ^ 31.
Hypothesis Hwm : 0 <= ds_w_mask ds < PL /\ PL <= 2 ^ 31.
Hypothesis Hpl : 0 <= ds_prev_length ds <= 258.
Hypothesis Hnice : 0 <= ds_nice_match ds <= 258.
Hypothesis Hlook : 0 <= ds_lookahead ds < 2 ^ 31.
Hypothesis Hgood : 0 <= ds_good_match ds < 2 ^ 31.
Hypothesis Hchain : 0 <= ds_max_chain_length ds < 2 ^ 31.
Hypothesis Hwsz : 262 <= ds_w_size ds < 2 ^ 31.

(* [comment removed for export] *)
Definition LF : franges := [(sp - 112, 112); (S + 176, 4)].

(* [comment removed for export] *)
Definition LINV (m : word -> option byte) (ms : Z) (sv : svals) : Prop :=
  agree_out LF mem m
  /\ cell s6u_segs m (S + 176) 4 ms
  /\ cell s6u_segs m (sp - 112 + 104) 8 (v1 sv)
  /\ cell s6u_segs m (sp - 112 + 96) 8 (v8 sv)
  /\ cell s6u_segs m (sp - 112 + 88) 8 (v9 sv)
  /\ cell s6u_segs m (sp - 112 + 80) 8 (v18 sv)
  /\ cell s6u_segs m (sp - 112 + 72) 8 (v19 sv)
  /\ cell s6u_segs m (sp - 112 + 64) 8 (v20 sv)
  /\ cell s6u_segs m (sp - 112 + 56) 8 (v21 sv)
  /\ cell s6u_segs m (sp - 112 + 48) 8 (v22 sv)
  /\ cell s6u_segs m (sp - 112 + 40) 8 (v23 sv)
  /\ cell s6u_segs m (sp - 112 + 32) 8 (v24 sv)
  /\ cell s6u_segs m (sp - 112 + 24) 8 (v25 sv)
  /\ cell s6u_segs m (sp - 112 + 16) 8 (v26 sv)
  /\ cell s6u_segs m (sp - 112 + 8) 8 (v27 sv)
  /\ mapped m (sp - 112) 112 /\ mapped m S ds6u_SIZE
  /\ (forall x, mem x <> None -> m x <> None).

Lemma LINV_win : forall m ms sv, LINV m ms sv -> cells s6u_segs m W 1 1 WL (wb w).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hwb Hwin.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6u_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  refine (cells_agree_out s6u_segs LF mem m W 1 1 WL (wb w) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6u_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

Lemma LINV_prev : forall m ms sv, LINV m ms sv -> cells s6u_segs m PV 2 2 PL (pb pv).
Proof using HPV Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hpb Hprev.
  intros m ms sv (Hag & _).
  assert (H0 : cells s6u_segs mem PV 2 2 PL (pb pv)).
  { intros i Hi. unfold pb. rewrite Z.mod_small by (apply Hpb; lia). exact (Hprev i Hi). }
  refine (cells_agree_out s6u_segs LF mem m PV 2 2 PL (pb pv) Hag _ _ _ _ H0); try lia.
  unfold LF. apply disj_franges_cons; [lia|]. apply disj_franges_cons; [unfold ds6u_SIZE in *; lia|].
  apply disj_franges_nil.
Qed.

(* [comment removed for export] *)
Lemma LINV_write_ms : forall m ms sv v,
  LINV m ms sv -> LINV (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 v)) v sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hsp p.
  intros m ms sv v (Hag & Hms & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & Hm1 & Hm2 & Hgr).
  unfold LINV. unfold ds6u_SIZE in *.
  split; [|split].
  - apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [exact Hag|].
    unfold LF. apply sub_franges_later. apply sub_franges_here; cbn; lia.
  - apply cell_write_same; cbn; lia.
  - repeat match goal with |- _ /\ _ => split end;
    try (apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); assumption).
    + apply mapped_wbytes. exact Hm1.
    + apply mapped_wbytes. exact Hm2.
    + intros x Hx. apply wbytes_grows. exact (Hgr x Hx).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.

Let wb_eqI : forall i j, arr_get w i = arr_get w j -> wb w i = wb w j := wb_eqI w.
Let wb_neI : forall i j, 0 <= i < WL -> 0 <= j < WL -> arr_get w i <> arr_get w j -> wb w i <> wb w j
  := wb_neI w Hwb.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

(* [comment removed for export] *)
Definition lmX : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrU.f_longest_match + 0x12c)); (addr! (AddrU.f_longest_match + 0x1b4)); (addr! (AddrU.f_longest_match + 0x2ac)); (addr! (AddrU.f_longest_match + 0x2c8)); (addr! (AddrU.f_longest_match + 0x318)); (addr! (AddrU.f_longest_match + 0x35c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (ESx 32 (EAdd (EVar 34) (ELit (-1))))) 0 1 0
          (EAdd (EAdd (EVar 33) (EVar 34)) (ELit (-1)));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37);
       AV (EAdd (EVar 46) (EAdd (EVar 36) (EVar 37))) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EVar 34) (EAdd (EVar 36) (EVar 37))) 0 1 0 (EAdd (EVar 37) (EVar 34));
       AV (EAdd (ESx 32 (EAdd (EVar 34) (ELit (-1)))) (EAdd (EVar 36) (EVar 37))) 0 1 0
          (EAdd (EAdd (EVar 37) (EVar 34)) (ELit (-1)));
       AV (EAdd (EVar 40) (EShl (EAnd (EVar 33) (EVar 41)) 1)) 0 2 1 (EAnd (EVar 33) (EVar 41))].

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac via1 Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
Local Ltac via2 Hb Ha H :=
  lazymatch type of H with getr _ ?r = _ => rewrite (Hb r eq_refl), (Ha r eq_refl); exact H end.

(* [comment removed for export] *)
Local Ltac sc_close :=
  unfold F1 in *; change (2 ^ 3) with 8 in *;
  szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia;
  first [ lia
        | zcond_close
        | apply even_plus_shl1; [assumption | lia | lia]
        | symex_read_auto | symex_sok_auto | symex_store_auto ].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition m_pro (sv : svals) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes mem
    (zw (sp + -8)) (Z_to_le_bytes 8 (v1 sv)))
    (zw (sp + -16)) (Z_to_le_bytes 8 (v8 sv)))
    (zw (sp + -24)) (Z_to_le_bytes 8 (v9 sv)))
    (zw (sp + -32)) (Z_to_le_bytes 8 (v18 sv)))
    (zw (sp + -40)) (Z_to_le_bytes 8 (v19 sv)))
    (zw (sp + -48)) (Z_to_le_bytes 8 (v20 sv)))
    (zw (sp + -56)) (Z_to_le_bytes 8 (v21 sv)))
    (zw (sp + -64)) (Z_to_le_bytes 8 (v22 sv)))
    (zw (sp + -72)) (Z_to_le_bytes 8 (v23 sv)))
    (zw (sp + -80)) (Z_to_le_bytes 8 (v24 sv)))
    (zw (sp + -88)) (Z_to_le_bytes 8 (v25 sv)))
    (zw (sp + -96)) (Z_to_le_bytes 8 (v26 sv)))
    (zw (sp + -104)) (Z_to_le_bytes 8 (v27 sv)).

Definition sv_of (regs : bvmap 5 word) : svals :=
  SV (bv_unsigned (getr regs 1)) (bv_unsigned (getr regs 8)) (bv_unsigned (getr regs 9))
     (bv_unsigned (getr regs 18)) (bv_unsigned (getr regs 19)) (bv_unsigned (getr regs 20))
     (bv_unsigned (getr regs 21)) (bv_unsigned (getr regs 22)) (bv_unsigned (getr regs 23))
     (bv_unsigned (getr regs 24)) (bv_unsigned (getr regs 25)) (bv_unsigned (getr regs 26))
     (bv_unsigned (getr regs 27)).

Definition pro_clob : list reg := [2; 5; 6; 7; 8; 9; 12; 13; 14; 15; 16; 17; 19; 20; 28; 29; 30; 31]%bv.

Local Ltac prun dirs cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 90%nat dirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 47); RVal (EVar 44); RVal (EVar 35);
     RVal (EVar 48); RVal (EVar 43); RVal (EVar 41); RVal (EVar 40)]
    [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
     (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
    NoRegions
    [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
     ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0'
    (mkst regs ((waddr! AddrU.f_longest_match) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ =>
          split; [ symex_reg HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?lm_limit_eq, ?lm_chain_eq by lia; rewrite ?wb_get by lia;
                   first [ zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
      end;
      fr_weak Hfr ]
  end.

(*                SPEED edition (             ,           ; proof-only,     ): the open-assert method (         's Ifw1
            /            , as in this family's BuildTree6u_5 text-local copy): symex_open = E1/SymEx2Tac.symex word for word,
   except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals 1-5 (the main branch,
   symex_sound with R HR Hfr Hms, is finished in the same sentence); ob_sc .. ob_sok = the tactics symex runs in those
   branches, word for word, then prun's tail on their leftovers (sc_close); prun_main = prun's tail on the run goal, with
   its run-goal branch tried first (a failing sc_close on the run goal leaves no proof term). The engine is unchanged. *)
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
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); sc_close.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); sc_close.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); sc_close.
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); sc_close.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); sc_close.
(* prun's run, over symex_open (the same arguments); R HR Hfr Hms are named by the caller *)
Local Ltac prun_open dirs cur R HR Hfr Hms :=
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex_open s6u_segs lmX 90%nat dirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 34); RVal (EVar 47); RVal (EVar 44); RVal (EVar 35);
     RVal (EVar 48); RVal (EVar 43); RVal (EVar 41); RVal (EVar 40)]
    [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
     (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
     (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
    NoRegions
    [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
     ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0'
    (mkst regs ((waddr! AddrU.f_longest_match) : word) m s6u_rom) R HR Hfr Hms
  end.
(* prun's tail on the run goal: its run-goal branch first, sc_close (prun's first branch) last *)
Local Ltac prun_main R HR Hfr Hms :=
  let A := fresh "A" in
  first
    [ exists R; split; [exact Hms|];
      repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ =>
          split; [ symex_reg HR r as A; unfold F1 in A; rewrite A;
                   rewrite ?lm_limit_eq, ?lm_chain_eq by lia; rewrite ?wb_get by lia;
                   first [ zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
      end;
      fr_weak Hfr
    | sc_close ].

Lemma prologue_step : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_longest_match) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x12c)) : word) (m_pro (sv_of regs)) s6u_rom)
    /\ getr R 12 = zw pl /\ getr R 13 = zw W /\ getr R 14 = zw (W + strstart) /\ getr R 15 = zw (ds_lookahead ds)
    /\ getr R 16 = zw nice /\ getr R 17 = zw limit
    /\ getr R 5 = zw (W + strstart + 258) /\ getr R 6 = zw (ds_w_mask ds) /\ getr R 7 = zw PV
    /\ getr R 28 = zw chain /\ getr R 29 = zw (Z.lxor W (-1)) /\ getr R 30 = zw (-1) /\ getr R 31 = zw (-3)
    /\ getr R 8 = zw 1 /\ getr R 9 = zw 250
    /\ getr R 19 = zw (arr_get w (strstart + pl - 1)) /\ getr R 20 = zw (arr_get w (strstart + pl))
    /\ getr R 2 = zw (sp - 112)
    /\ (forall r : reg, reg_in r pro_clob = false -> getr R r = getr regs r).
Proof using HPV HS HS8 HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hmap_sp Hnice Hpl Hsc Hsp Hstr Hwin Hwm Hwsz wb_get.
  intros regs cur H10 H11 H2 Hcur Hst1.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells s6u_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6u_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6u_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6u_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6u_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6u_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6u_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6u_prev _ _ _ _ Hsc) as F7_. pose proof (ds6u_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6u_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6u_lookahead _ _ _ _ Hsc) as F10_.
  pose proof Hmap_sp as Hm1. unfold mapped in Hm1. unfold ds6u_SIZE in *.
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP Hmap_S HPV2.
  cbn zeta.
  (*                 the 2 x 2 cases one bullet each (the same goal order); each run over symex_open, its five asserts
     as their own sentences (last goal first), then prun's tail on the run goal *)
  destruct (Z.eq_dec (ds_prev_length ds) 0) as [P0|P0]; [|assert (P1 : 1 <= ds_prev_length ds) by lia];
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3].
  - prun_open [false; false; false; false; false; false; false; false; false; false; true] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; false] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; true] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
  - prun_open [false; false; false; false; false; false; false; false; false; false; false] cur R HR Hfr Hms.
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
    prun_main R HR Hfr Hms.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac lrun dirs cur best se se1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 40%nat dirs NoReads
    [(11, EVar 33); (12, EVar 34); (13, EVar 36); (14, EAdd (EVar 36) (EVar 37));
     (20, EVar 38); (19, EVar 39); (29, EXor (EVar 36) (ELit (-1))); (30, ELit (-1)); (31, ELit (-3))]
    [(33%nat, 2 ^ 31); (34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (38%nat, 256); (39%nat, 256)]
    NoRegions
    [0; cur; best; 0; W; strstart; se; se1] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (22%bv : reg) as A; symex_reg HR (21%bv : reg) as B;
                       split; [rewrite A; zw_solve | rewrite B; zw_solve] ] |];
      fr_weak Hfr ]
  end.

Lemma body_step : forall regs m ms sv cur best se se1,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 13 = zw W ->
  getr regs 14 = zw (W + strstart) -> getr regs 20 = zw se -> getr regs 19 = zw se1 ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  let rej := negb (arr_get w (cur + best) =? se)
             || negb (arr_get w (cur + best - 1) =? se1)
             || negb (arr_get w cur =? arr_get w strstart)
             || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1)) in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom)
          (mkst R (if rej then ((waddr! (AddrU.f_longest_match + 0x318)) : word) else ((waddr! (AddrU.f_longest_match + 0x1b4)) : word)) m s6u_rom)
    /\ (rej = false -> getr R 22 = zw 0 /\ getr R 21 = zw (W + cur))
    /\ (forall r : reg, reg_in r [21; 22; 23; 24]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_get.
  intros regs m ms sv cur best se se1 HI H11 H12 H13 H14 H20 H19 H29 H30 H31 Hcur Hbest Hse Hse1.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  pose proof (wb_get (cur + best) ltac:(lia)) as E1.
  pose proof (wb_get (cur + best + -1) ltac:(lia)) as E2. replace (cur + best + -1) with (cur + best - 1) in E2 at 2 by lia.
  pose proof (wb_get cur ltac:(lia)) as E3. pose proof (wb_get strstart ltac:(lia)) as E4.
  pose proof (wb_get (cur + 1) ltac:(lia)) as E5. pose proof (wb_get (strstart + 1) ltac:(lia)) as E6.
  cbn zeta.
  (* best_len 0 (prev_length 0) or not: the offset best - 1 is -1 or >= 0, which the UBSan pointer checks see *)
  (*                 the same case tree first (2 x 5 leaves, in the same order), then one run per sentence, last goal
     first (each lrun closes its goal) *)
  destruct (Z.eq_dec best 0) as [B0|B0]; [|assert (B1 : 1 <= best) by lia];
  (destruct (Z.eqb_spec (arr_get w (cur + best)) se) as [C1|C1]; cbn [negb orb];
   [ destruct (Z.eqb_spec (arr_get w (cur + best - 1)) se1) as [C2|C2]; cbn [negb orb];
     [ destruct (Z.eqb_spec (arr_get w cur) (arr_get w strstart)) as [C3|C3]; cbn [negb orb];
       [ destruct (Z.eqb_spec (arr_get w (cur + 1)) (arr_get w (strstart + 1))) as [C4|C4]; cbn [negb orb]
       | ]
     | ]
   | ]).
  10: lrun [false; false; false; true] cur best se se1.
  9: lrun [false; false; false; false; false; false; false; true] cur best se se1.
  8: lrun [false; false; false; false; false; false; false; false; true] cur best se se1.
  7: lrun [false; false; false; false; false; false; false; false; false; false; false; true] cur best se se1.
  6: lrun [false; false; false; false; false; false; false; false; false; false; false; false; false; false] cur best se se1.
  5: lrun [false; false; false; true] cur best se se1.
  4: lrun [false; false; false; false; false; false; false; true] cur best se se1.
  3: lrun [false; false; false; false; false; false; false; false; true] cur best se se1.
  2: lrun [false; false; false; false; false; false; false; false; false; false; false; true] cur best se se1.
  1: lrun [false; false; false; false; false; false; false; false; false; false; false; false; false; false] cur best se se1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lmC : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrU.f_longest_match + 0x12c)); (addr! (AddrU.f_longest_match + 0x1b4)); (addr! (AddrU.f_longest_match + 0x2ac)); (addr! (AddrU.f_longest_match + 0x2c8)); (addr! (AddrU.f_longest_match + 0x318)); (addr! (AddrU.f_longest_match + 0x35c))]
      [AV (EAdd (EAdd (EVar 32) (EVar 33)) (EVar 35)) 0 1 0 (EAdd (EVar 33) (EVar 35));
       AV (EAdd (EAdd (EVar 32) (EVar 34)) (EVar 35)) 0 1 0 (EAdd (EVar 34) (EVar 35))].

Local Ltac norm_idx :=
  repeat match goal with
  | |- context [?x + Zpos ?a + Zpos ?b] =>
      let c := eval vm_compute in (Zpos a + Zpos b) in
      replace (x + Zpos a + Zpos b) with (x + c) by lia
  end.

Local Ltac crun dirs k cur :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A22 := fresh "A22" in let A26 := fresh "A26" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmC 80%nat dirs NoReads
     [(14, EAdd (EVar 32) (EVar 33)); (21, EAdd (EVar 32) (EVar 34)); (22, EVar 35);
      (9, ELit 250); (30, ELit (-1)); (31, ELit (-3))]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] NoRegions
     [W; strstart; cur; k] NoVals F1 F0' (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | symex_reg HR (22%bv : reg) as A22; symex_reg HR (26%bv : reg) as A26;
      eexists R, _, _, _; split; [reflexivity|]; ltb_tf;
      split; [exact Hms|];
      split; [first [intros; discriminate | intros _; split; [rewrite A22; zw_solve | apply Hfr; reflexivity]] |];
      split; [first [intros; discriminate | intros _; rewrite A26; zw_solve] |];
      fr_weak Hfr ]
  end.

(*                 cmp_round's tail (bytes +9 / +10 and the two end runs) as its own lemma, so each Qed checks about half
   of the ten runs (cmp_round's Qed was 2.5 s u): cmp_round's premises + the six equal bytes +3 .. +8, its conclusion; the
   proof is cmp_round's, with the first six destructs' unequal branches refuted by those premises *)
Lemma cmp_round_hi : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) ->
  arr_get w (strstart + k + 4) = arr_get w (cur + k + 4) ->
  arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) ->
  arr_get w (strstart + k + 6) = arr_get w (cur + k + 6) ->
  arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) ->
  arr_get w (strstart + k + 8) = arr_get w (cur + k + 8) ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) else ((waddr! (AddrU.f_longest_match + 0x2ac)) : word)) m s6u_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 22 = zw (k + 8) /\ getr R 21 = getr regs 21)
    /\ (ok && (sc' <? strend) = false -> getr R 26 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  intros regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur Q1 Q2 Q3 Q4 Q5 Q6.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1]; [| exfalso; exact (N1 Q1)].
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2]; [| exfalso; exact (N2 Q2)].
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3]; [| exfalso; exact (N3 Q3)].
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4]; [| exfalso; exact (N4 Q4)].
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5]; [| exfalso; exact (N5 Q5)].
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6]; [| exfalso; exact (N6 Q6)].
  pose proof (wb_eqI _ _ E6) as Ew6.
  clear Q1 Q2 Q3 Q4 Q5 Q6.   (* the context of the original at this point *)
  destruct (Z.eqb_spec (arr_get w (strstart + k + 9)) (arr_get w (cur + k + 9))) as [E7|N7].
  2: { pose proof (wb_neI (strstart + k + 9) (cur + k + 9) ltac:(lia) ltac:(lia) N7) as Nw7.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E7) as Ew7.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 10)) (arr_get w (cur + k + 10))) as [E8|N8].
  2: { pose proof (wb_neI (strstart + k + 10) (cur + k + 10) ltac:(lia) ltac:(lia) N8) as Nw8.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E8) as Ew8.
  destruct (Z_lt_le_dec (k + 10) 258) as [L|L].
  - crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
          false; false; false; false; false; false; false; false; false; false; true] k cur.
  - crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
          false; false; false; false; false; false; false; false; false; false; false] k cur.
Qed.

Lemma cmp_round : forall regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> 0 <= cur < strstart ->
  exists R sc' mt' (ok : bool),
    lm_cmpk 8 w (strstart + k + 2) (cur + k + 2) = (sc', mt', ok)
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom)
              (mkst R (if ok && (sc' <? strend) then ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) else ((waddr! (AddrU.f_longest_match + 0x2ac)) : word)) m s6u_rom)
    /\ (ok && (sc' <? strend) = true -> getr R 22 = zw (k + 8) /\ getr R 21 = getr regs 21)
    /\ (ok && (sc' <? strend) = false -> getr R 26 = zw (W + sc'))
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  intros regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur.
  (*                 bytes +3 .. +8 all equal: cmp_round_hi; otherwise the original walk, whose all-equal branch is now
     contradictory *)
  assert (DEC : (arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) /\ arr_get w (strstart + k + 4) = arr_get w (cur + k + 4)
                 /\ arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) /\ arr_get w (strstart + k + 6) = arr_get w (cur + k + 6)
                 /\ arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) /\ arr_get w (strstart + k + 8) = arr_get w (cur + k + 8))
                \/ ~ (arr_get w (strstart + k + 3) = arr_get w (cur + k + 3) /\ arr_get w (strstart + k + 4) = arr_get w (cur + k + 4)
                 /\ arr_get w (strstart + k + 5) = arr_get w (cur + k + 5) /\ arr_get w (strstart + k + 6) = arr_get w (cur + k + 6)
                 /\ arr_get w (strstart + k + 7) = arr_get w (cur + k + 7) /\ arr_get w (strstart + k + 8) = arr_get w (cur + k + 8))).
  { destruct (Z.eq_dec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [D1|D1];
      [| right; intros (D & _); exact (D1 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [D2|D2];
      [| right; intros (_ & D & _); exact (D2 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [D3|D3];
      [| right; intros (_ & _ & D & _); exact (D3 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [D4|D4];
      [| right; intros (_ & _ & _ & D & _); exact (D4 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [D5|D5];
      [| right; intros (_ & _ & _ & _ & D & _); exact (D5 D)].
    destruct (Z.eq_dec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [D6|D6];
      [ left; exact (conj D1 (conj D2 (conj D3 (conj D4 (conj D5 D6)))))
      | right; intros (_ & _ & _ & _ & _ & D); exact (D6 D) ]. }
  destruct DEC as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6)|NOTALL0].
  { exact (cmp_round_hi regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur Q1 Q2 Q3 Q4 Q5 Q6). }
  (* kept behind a unit argument, so that lia does not case-split this negated conjunction in every run's side goals *)
  pose proof (fun _ : unit => NOTALL0) as NOTALL. clear NOTALL0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  clear HI pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  cbn [lm_cmpk]. norm_idx.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 3)) (arr_get w (cur + k + 3))) as [E1|N1].
  2: { pose proof (wb_neI (strstart + k + 3) (cur + k + 3) ltac:(lia) ltac:(lia) N1) as Nw1.
       crun [false; false; true] k cur. }
  pose proof (wb_eqI _ _ E1) as Ew1.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 4)) (arr_get w (cur + k + 4))) as [E2|N2].
  2: { pose proof (wb_neI (strstart + k + 4) (cur + k + 4) ltac:(lia) ltac:(lia) N2) as Nw2.
       crun [false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E2) as Ew2.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 5)) (arr_get w (cur + k + 5))) as [E3|N3].
  2: { pose proof (wb_neI (strstart + k + 5) (cur + k + 5) ltac:(lia) ltac:(lia) N3) as Nw3.
       crun [false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E3) as Ew3.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 6)) (arr_get w (cur + k + 6))) as [E4|N4].
  2: { pose proof (wb_neI (strstart + k + 6) (cur + k + 6) ltac:(lia) ltac:(lia) N4) as Nw4.
       crun [false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E4) as Ew4.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 7)) (arr_get w (cur + k + 7))) as [E5|N5].
  2: { pose proof (wb_neI (strstart + k + 7) (cur + k + 7) ltac:(lia) ltac:(lia) N5) as Nw5.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true] k cur. }
  pose proof (wb_eqI _ _ E5) as Ew5.
  destruct (Z.eqb_spec (arr_get w (strstart + k + 8)) (arr_get w (cur + k + 8))) as [E6|N6].
  2: { pose proof (wb_neI (strstart + k + 8) (cur + k + 8) ltac:(lia) ltac:(lia) N6) as Nw6.
       crun [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
             false; false; false; true] k cur. }
  (*                 here bytes +3 .. +8 are all equal, which NOTALL refutes (the rest is cmp_round_hi) *)
  exfalso. exact (NOTALL tt (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6)))))).
Qed.

(* [comment removed for export] *)
Lemma cmp_loop : forall n regs m ms sv k cur,
  LINV m ms sv ->
  getr regs 14 = zw (W + strstart) -> getr regs 21 = zw (W + cur) -> getr regs 22 = zw k ->
  getr regs 9 = zw 250 -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  0 <= k <= 248 -> (256 - k) mod 8 = 0 -> 256 - k <= 8 * Z.of_nat n -> 0 <= cur < strstart ->
  let scan' := lm_cmp_loop n w (strstart + k + 2) (cur + k + 2) strend in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x1b4)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom)
    /\ getr R 26 = zw (W + scan')
    /\ (forall r : reg, reg_in r [1; 18; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r = getr regs r).
Proof using HW Hchain Hdisj_SW Hdisj_spW Hgood Hlook Hstr Hwin wb_neI.
  induction n as [|n IH]; intros regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hmod Hfuel Hcur; [lia|].
  destruct (cmp_round regs m ms sv k cur HI H14 H21 H22 H9 H30 H31 Hk Hcur)
    as (R1 & sc' & mt' & ok & Hck & Hms1 & HC & HX & Hfr1).
  pose proof (lm_cmpk_bound _ _ _ _ _ _ _ Hck) as Hb. change (Z.of_nat 8) with 8 in Hb.
  cbn zeta. cbn [lm_cmp_loop]. rewrite Hck.
  destruct ok.
  - destruct (lm_cmpk_true _ _ _ _ _ _ Hck) as [-> ->]. change (Z.of_nat 8) with 8 in *.
    destruct (Z_lt_le_dec (strstart + k + 2 + 8) strend) as [L|L].
    + (* [comment removed for export] *)
      rewrite (proj2 (Z.ltb_lt _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      destruct (HC eq_refl) as [A22 A21].
      assert (Hm8 : (256 - k - 8) mod 8 = 0) by (rewrite Zminus_mod, Hmod; reflexivity).
      pose proof (mod8_pos_ge (256 - k - 8) ltac:(lia) Hm8) as Hk8.
      destruct (IH R1 m ms sv (k + 8) cur HI ltac:(via1 Hfr1 H14) ltac:(rewrite A21; exact H21) A22
                  ltac:(via1 Hfr1 H9) ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31) ltac:(lia)
                  ltac:(replace (256 - (k + 8)) with (256 - k - 8) by lia; exact Hm8)
                  ltac:(lia) Hcur)
        as (R2 & Hms2 & B26 & Hfr2).
      replace (strstart + (k + 8) + 2) with (strstart + k + 2 + 8) in * by lia.
      replace (cur + (k + 8) + 2) with (cur + k + 2 + 8) in * by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      split; [exact B26|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
    + rewrite (proj2 (Z.ltb_ge _ _) L) in Hms1, HC, HX |- *. cbn [andb] in Hms1, HC, HX |- *.
      exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
  - cbn [andb] in Hms1, HX.
    exists R1. split; [exact Hms1|]. split; [exact (HX eq_refl) | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac x1run dirs best len :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 20%nat dirs NoReads
    [(5, EAdd (EAdd (EVar 36) (EVar 37)) (ELit 258)); (26, EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46));
     (12, EVar 34); (8, ELit 1)]
    [(34%nat, 259); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (46%nat, 259)]
    NoRegions
    [0; 0; best; 0; W; strstart; 0; 0; 0; 0; 0; 0; 0; 0; len] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; szw_small; lia ] |];
      fr_weak Hfr ]
  end.

Lemma x1_step : forall regs m best len,
  getr regs 5 = zw (W + strstart + 258) -> getr regs 26 = zw (W + strstart + len) ->
  getr regs 12 = zw best -> getr regs 8 = zw 1 ->
  0 <= best <= 258 -> 2 <= len <= 258 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x2ac)) : word) m s6u_rom)
          (mkst R (if best <? len then ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) else ((waddr! (AddrU.f_longest_match + 0x318)) : word)) m s6u_rom)
    /\ (best <? len = true -> getr R 21 = zw len)
    /\ (forall r : reg, reg_in r [18; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HW Hstr.
  intros regs m best len H5 H26 H12 H8 Hbest Hlen.
  clear pb_get Hsc Hwin Hprev Hpb HS HPV HS8 HPV2 Hsp Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP
        Hmap_sp Hmap_S Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hret.
  destruct (Z.ltb_spec best len) as [C|C].
  - x1run [false; false; false] best len.
  - x1run [false; false; true] best len.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition clampv (b : Z) : Z := if b <=? ds_lookahead ds then b else ds_lookahead ds.

Local Ltac x2run dirs cur len nice :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 30%nat dirs NoReads
    [(10, EVar 32); (11, EVar 33); (21, EVar 46); (16, EVar 43); (15, EVar 44);
     (14, EAdd (EVar 36) (EVar 37))]
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31);
     (46%nat, 259)]
    NoRegions
    [S; cur; 0; 0; W; strstart; 0; 0; 0; 0; 0; nice; ds_lookahead ds; 0; len] NoVals F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) m s6u_rom) R HR Hfr Hms;
  first
    [ sc_close
    | exists R; split; [exact Hms|];
      symex_reg HR (12%bv : reg) as A; split; [rewrite A; unfold clampv; zw_solve|];
      split; [ first [ intros; discriminate
                     | intros _; symex_reg HR (19%bv : reg) as B; symex_reg HR (20%bv : reg) as C;
                       unfold F1 in B, C; rewrite wb_get in B by lia; rewrite wb_get in C by lia;
                       split; [rewrite B; zw_solve | rewrite C; zw_solve] ] |];
      fr_weak Hfr ]
  end.

Lemma x2_step : forall regs m ms sv cur len nice,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 21 = zw len -> getr regs 16 = zw nice ->
  getr regs 15 = zw (ds_lookahead ds) -> getr regs 14 = zw (W + strstart) ->
  0 <= cur < 2 ^ 31 -> 2 <= len <= 258 -> 0 <= nice <= 258 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x2c8)) : word) m s6u_rom)
          (mkst R (if nice <=? len then ((waddr! (AddrU.f_longest_match + 0x35c)) : word) else ((waddr! (AddrU.f_longest_match + 0x318)) : word))
                  (wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) s6u_rom)
    /\ getr R 12 = zw (if nice <=? len then clampv len else len)
    /\ (nice <=? len = false ->
        getr R 19 = zw (arr_get w (strstart + len - 1)) /\ getr R 20 = zw (arr_get w (strstart + len)))
    /\ (forall r : reg, reg_in r [12; 18; 19; 20]%bv = false -> getr R r = getr regs r).
Proof using HS HW Hchain Hdisj_SW Hdisj_spS Hdisj_spW Hgood Hlook Hsp Hstr Hwin wb_get.
  intros regs m ms sv cur len nice HI H10 H11 H21 H16 H15 H14 Hcur Hlen Hnice0.
  pose proof (LINV_win m ms sv HI) as Hcw.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  destruct HI as (Hag & Hms0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm1 & Hm2 & Hgr).
  unfold mapped in Hm1, Hm2.
  clear pb_get Hsc Hwin Hprev Hpb HPV HS8 HPV2 Hdisj_spW Hdisj_spP Hdisj_SP Hmap_sp Hmap_S Hwm Hpl Hnice
        Hgood Hchain Hwsz Hret.
  unfold ds6u_SIZE in *.
  destruct (Z.leb_spec nice len) as [C1|C1].
  - destruct (Z_lt_le_dec len (ds_lookahead ds)) as [C2|C2].
    + x2run [true; false] cur len nice.
    + x2run [true; true] cur len nice.
  - x2run [false; false; false; false; false] cur len nice.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* the chain counter: x28 holds szwrap 32 of the 32-bit count; addw -1 is wrap32 (count - 1) *)
Lemma lm_mod64_32 : forall a, (a mod 2 ^ 64) mod 2 ^ 32 = a mod 2 ^ 32.
Proof using Hchain Hgood Hlook S p.
  intros a. rewrite (Z.mod_eq a (2 ^ 64)) by lia.
  replace (a - 2 ^ 64 * (a / 2 ^ 64)) with (a + (- (2 ^ 32 * (a / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Lemma szw32_dec : forall c, szwrap 32 (szwrap 32 c mod 2 ^ 64 + -1) = szwrap 32 (wrap32 (c - 1)).
Proof using Hchain Hgood Hlook S p.
  intros c.
  rewrite <- (szwrap_mod 32 (szwrap 32 c mod 2 ^ 64 + -1)) by lia.
  rewrite <- (szwrap_mod 32 (wrap32 (c - 1))) by lia. f_equal.
  rewrite wrap32_mod, Z.mod_mod by lia.
  rewrite Z.add_mod by lia. rewrite lm_mod64_32, szwrap32_mod. rewrite <- Z.add_mod by lia.
  first [reflexivity | f_equal; lia].
Qed.

Lemma szw32_zero : forall d, 0 <= d < 2 ^ 32 ->
  (d = 0 -> szwrap 32 d mod 2 ^ 64 = 0 /\ szwrap 32 d = 0) /\
  (d <> 0 -> szwrap 32 d mod 2 ^ 64 <> 0 /\ szwrap 32 d <> 0).
Proof using HPV HS Hchain Hgood Hlook.
  intros d Hd. split; intros Hz.
  - subst d. split; reflexivity.
  - destruct (Z_lt_le_dec d (2 ^ 31)) as [Hl|Hl].
    + rewrite szwrap32_small by lia. rewrite Z.mod_small by lia. lia.
    + assert (E : szwrap 32 d = d - 2 ^ 32).
      { rewrite <- (szwrap32_small (d - 2 ^ 32)) by lia.
        rewrite <- (szwrap_mod 32 d) by lia. rewrite <- (szwrap_mod 32 (d - 2 ^ 32)) by lia. f_equal.
        replace (d - 2 ^ 32) with (d + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. reflexivity. }
      assert (E2 : (d - 2 ^ 32) mod 2 ^ 64 = d - 2 ^ 32 + 2 ^ 64).
      { replace (d - 2 ^ 32) with ((d - 2 ^ 32 + 2 ^ 64) + (-1) * 2 ^ 64) at 1 by lia.
        rewrite Z_mod_plus_full. apply Z.mod_small. lia. }
      rewrite E, E2. lia.
Qed.

(* the walk's fuel: lm_fuel gives 2^32 trips for a 0 count, else the count *)
Lemma lm_fuel_ge : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat (lm_fuel c).
Proof using Hchain Hgood Hlook S p.
  intros c Hc. unfold lm_fuel. destruct (Z.eqb_spec c 0) as [E|E]; cbv beta iota.
  - rewrite positive_nat_Z. lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma lm_fuel_pos : forall c, 0 <= c -> (if c =? 0 then 4294967296 else c) <= Z.of_nat 0 -> False.
Proof using Hchain Hgood Hlook S p. intros c Hc. destruct (Z.eqb_spec c 0); intros Hf; cbv beta iota in Hf; lia. Qed.

Lemma lm_fuel_next : forall c c' n, 0 <= c < 2 ^ 32 -> 1 <= c' -> c' = wrap32 (c - 1) ->
  (if c =? 0 then 4294967296 else c) <= Z.of_nat (Datatypes.S n) ->
  (if c' =? 0 then 4294967296 else c') <= Z.of_nat n.
Proof using Hchain Hgood Hlook S p.
  intros c c' n Hc H1 -> Hf. rewrite Nat2Z.inj_succ in Hf.
  assert (H : wrap32 (c - 1) <= Z.of_nat n).
  { rewrite wrap32_mod. revert Hf. destruct (Z.eqb_spec c 0) as [E|E]; intros Hf; cbv beta iota in Hf.
    - subst c. change ((0 - 1) mod 2 ^ 32) with 4294967295. lia.
    - rewrite Z.mod_small by lia. lia. }
  destruct (Z.eqb_spec (wrap32 (c - 1)) 0); [lia | exact H].
Qed.

Local Ltac nrun dirs cur chain limit best Hpv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in let B := fresh "B" in let C := fresh "C" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmX 30%nat dirs NoReads
      [(11, EVar 33); (6, EVar 41); (7, EVar 40); (17, EVar 42); (28, EVar 35); (12, EVar 34); (15, EVar 44)]
      [(33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 64); (40%nat, 2 ^ 63); (41%nat, 2 ^ 31);
       (42%nat, 2 ^ 31); (44%nat, 2 ^ 31)] NoRegions
      [0; cur; best; szwrap 32 chain mod 2 ^ 64; 0; 0; 0; 0; PV; ds_w_mask ds; limit; 0; ds_lookahead ds] NoVals F1 F0'
      (mkst regs ((waddr! (AddrU.f_longest_match + 0x318)) : word) m s6u_rom) R HR Hfr Hms;
  first [ unfold F1 in *; rewrite ?Hpv; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
        | sc_close
        | exists R; split; [exact Hms|];
          symex_reg HR (11%bv : reg) as A; unfold F1 in A; rewrite Hpv in A;
          symex_reg HR (28%bv : reg) as B;
          symex_reg HR (12%bv : reg) as C;
          split; [exact A|]; split; [rewrite B; first [assumption | exact (zw_mod _)]|]; split; [rewrite C; unfold clampv; zw_solve|]; fr_weak Hfr ]
  end.

Lemma next_step : forall regs m ms sv cur chain limit best,
  LINV m ms sv ->
  getr regs 11 = zw cur -> getr regs 6 = zw (ds_w_mask ds) -> getr regs 7 = zw PV ->
  getr regs 17 = zw limit -> getr regs 28 = zw (szwrap 32 chain) -> getr regs 12 = zw best -> getr regs 15 = zw (ds_lookahead ds) ->
  0 <= cur < 2 ^ 31 -> 0 <= chain < 2 ^ 32 -> 0 <= limit < 2 ^ 31 -> 0 <= best <= 258 ->
  let cur' := arr_get pv (Z.land cur (ds_w_mask ds)) in
  let cont := (limit <? cur') && negb (Z.eqb (wrap32 (chain - 1)) 0) in
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x318)) : word) m s6u_rom)
              (mkst R (if cont then ((waddr! (AddrU.f_longest_match + 0x12c)) : word) else ((waddr! (AddrU.f_longest_match + 0x35c)) : word)) m s6u_rom)
    /\ getr R 11 = zw cur'
    /\ getr R 28 = zw (szwrap 32 (if limit <? cur' then wrap32 (chain - 1) else chain))
    /\ getr R 12 = zw (if cont then best else clampv best)
    /\ (forall r : reg, reg_in r [11; 12; 18; 21; 28]%bv = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS Hchain Hdisj_SP Hdisj_spP Hgood Hlook Hprev Hwm pb_get.
  intros regs m ms sv cur chain limit best HI H11 H6 H7 H17 H28 H12 H15 Hcur Hch Hlim Hbest.
  pose proof (LINV_prev m ms sv HI) as Hcp.
  pose proof (fun j (_ : 0 <= j < PL) => pb_range pv j) as Hpr.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hidx : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (pb_get (Z.land cur (ds_w_mask ds)) Hidx) as Hpv.
  pose proof (pb_range pv (Z.land cur (ds_w_mask ds))) as Hcr.
  assert (H28m : getr regs 28 = zw (szwrap 32 chain mod 2 ^ 64)) by (rewrite zw_mod; exact H28).
  pose proof (Z.mod_pos_bound (szwrap 32 chain) (2 ^ 64) ltac:(lia)) as Hvm.
  pose proof (szw32_zero (wrap32 (chain - 1)) (wrap32_range (chain - 1))) as Hsz.
  assert (Hdec64 : szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1) mod 2 ^ 64
                   = szwrap 32 (wrap32 (chain - 1)) mod 2 ^ 64) by (rewrite szw32_dec; reflexivity).
  assert (Hdec28 : zw (szwrap 32 (szwrap 32 chain mod 2 ^ 64 + -1)) = zw (szwrap 32 (wrap32 (chain - 1))))
    by (rewrite szw32_dec; reflexivity).
  clear HI Hsc Hwin Hprev HS HW HS8 Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP Hmap_sp Hmap_S
        Hpl Hnice Hgood Hchain Hwsz Hret Hstr.
  cbn zeta.
  destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [C1|C1]; cbn [andb negb].
  - destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [C2|C2]; cbn [negb].
    + destruct (Z_lt_le_dec best (ds_lookahead ds)).   (*                 one run per sentence *)
      2: nrun [false; false; false; false; false; false; false] cur chain limit best Hpv.
      1: nrun [false; false; false; false; false; false; true] cur chain limit best Hpv.
    + nrun [false; false; false; false; false; true] cur chain limit best Hpv.
  - destruct (Z_lt_le_dec best (ds_lookahead ds)).   (*                 one run per sentence *)
    2: nrun [false; false; false; false; true; false] cur chain limit best Hpv.
    1: nrun [false; false; false; false; true; true] cur chain limit best Hpv.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition sv_ok (sv : svals) : Prop :=
  0 <= v1 sv < 2 ^ 64 /\ 0 <= v8 sv < 2 ^ 64 /\ 0 <= v9 sv < 2 ^ 64 /\ 0 <= v18 sv < 2 ^ 64
  /\ 0 <= v19 sv < 2 ^ 64 /\ 0 <= v20 sv < 2 ^ 64 /\ 0 <= v21 sv < 2 ^ 64 /\ 0 <= v22 sv < 2 ^ 64
  /\ 0 <= v23 sv < 2 ^ 64 /\ 0 <= v24 sv < 2 ^ 64 /\ 0 <= v25 sv < 2 ^ 64 /\ 0 <= v26 sv < 2 ^ 64
  /\ 0 <= v27 sv < 2 ^ 64.

Lemma sv_of_ok : forall regs, sv_ok (sv_of regs).
Proof using .
  intros regs. unfold sv_ok, sv_of; cbn [v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27].
  repeat split; apply u64_range.
Qed.

Definition lmE : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 46%nat] [(addr! (AddrU.f_longest_match + 0x12c))] [].

Local Ltac erun resv sv :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let A := fresh "A" in
  lazymatch goal with |- context [mkst ?regs _ ?m s6u_rom] =>
  symex s6u_segs lmE 20%nat NoDirs
    [RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh; RFresh]
    [(12, EVar 34); (2, EVar 45)]
    [(34%nat, 2 ^ 31); (45%nat, 2 ^ 63)]
    NoRegions
    [0; 0; resv; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; sp - 112]
    [bv_unsigned ra; v8 sv; v9 sv; v18 sv; v19 sv; v20 sv; v21 sv; v22 sv; v23 sv; v24 sv; v25 sv; v26 sv; v27 sv] F1 F0'
    (mkst regs ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m s6u_rom) R HR Hfr Hms;
  first
  [ sc_close
  | exists R; split; [exact Hms|];
    repeat lazymatch goal with
      | |- getr R ?r = _ /\ _ => split; [ symex_reg HR r as A; rewrite A; zw_solve |]
      end;
    fr_weak Hfr ]
  end.

Lemma exit_step : forall regs m ms sv resv,
  LINV m ms sv -> sv_ok sv -> v1 sv = bv_unsigned ra ->
  getr regs 12 = zw resv -> getr regs 2 = zw (sp - 112) -> 0 <= resv < 2 ^ 31 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m s6u_rom) (mkst R ra m s6u_rom)
    /\ getr R 10 = zw resv
    /\ getr R 8 = zw (v8 sv) /\ getr R 9 = zw (v9 sv) /\ getr R 18 = zw (v18 sv)
    /\ getr R 19 = zw (v19 sv) /\ getr R 20 = zw (v20 sv) /\ getr R 21 = zw (v21 sv)
    /\ getr R 22 = zw (v22 sv) /\ getr R 23 = zw (v23 sv) /\ getr R 24 = zw (v24 sv)
    /\ getr R 25 = zw (v25 sv) /\ getr R 26 = zw (v26 sv) /\ getr R 27 = zw (v27 sv)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
        getr R r = getr regs r).
Proof using HF0 HF1 Hret Hsp.
  intros regs m ms sv resv HI Hsv Hv1 H12 H2 Hresv.
  destruct HI as (Hag & Hms0 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & Hm1 & Hm2 & Hgr).
  destruct Hsv as (R1 & R8 & R9 & R18 & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27).
  rewrite Hv1 in C1, R1.
  clear pb_get Hsc Hwin Hprev Hpb HS HW HPV HS8 HPV2 Hdisj_spS Hdisj_spW Hdisj_spP Hdisj_SW Hdisj_SP Hmap_sp Hmap_S
        Hwm Hpl Hnice Hgood Hchain Hwsz Hstr Hlook.
  erun resv sv.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition trip_clob : list reg := [1; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28]%bv.

Lemma trip : forall regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 13 = zw W -> getr regs 14 = zw (W + strstart) -> getr regs 5 = zw (W + strstart + 258) ->
  getr regs 20 = zw se -> getr regs 19 = zw se1 -> getr regs 7 = zw PV -> getr regs 6 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 15 = zw (ds_lookahead ds) ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  getr regs 8 = zw 1 -> getr regs 9 = zw 250 ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 ->
  let '(s', best', se1', se', cur', chain', cont) :=
    longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom)
          (mkst R (if cont then ((waddr! (AddrU.f_longest_match + 0x12c)) : word) else ((waddr! (AddrU.f_longest_match + 0x35c)) : word)) m' s6u_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 11 = zw cur' /\ getr R 12 = zw (if cont then best' else clampv best') /\ getr R 28 = zw (szwrap 32 chain')
    /\ (cont = true -> getr R 20 = zw se' /\ getr R 19 = zw se1')
    /\ 0 <= best' <= 258 /\ 0 <= se' < 256 /\ 0 <= se1' < 256 /\ 0 <= cur' < 2 ^ 31
    /\ (cont = true -> 1 <= chain' < 2 ^ 32 /\ chain' = wrap32 (chain - 1) /\ 1 <= cur')
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19 H7 H6 H17 H16 H15
         H29 H30 H31 H8 H9 Hcur Hbest Hch Hse Hse1 Hnice0 Hlim.
  pose proof (body_step regs m ms sv cur best se se1 HI H11 H12 H13 H14 H20 H19 H29 H30 H31 Hcur Hbest Hse Hse1) as HB.
  cbn zeta in HB. destruct HB as (R1 & Hms1 & HC & Hfr1).
  unfold longest_match_body, MAX_MATCH. cbv zeta. rewrite ?sms_window, ?sms_strstart.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hwm' : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (Hpb _ Hwm') as Hcur'.
  destruct (negb (arr_get w (cur + best) =? se) || negb (arr_get w (cur + best - 1) =? se1)
            || negb (arr_get w cur =? arr_get w strstart)
            || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1))) eqn:Hrej.
  - (* [comment removed for export] *)
    cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
    destruct (next_step R1 m ms sv cur chain limit best HI
                ltac:(via1 Hfr1 H11) ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H7) ltac:(via1 Hfr1 H17)
                ltac:(via1 Hfr1 H28) ltac:(via1 Hfr1 H12) ltac:(via1 Hfr1 H15) ltac:(lia) Hch Hlim ltac:(lia))
      as (R2 & Hms2 & A11 & A28 & A12 & Hfr2).
        destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
      [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms2, A12 |- *; cbv beta iota zeta.
    all: exists R2, m, ms.
    all: split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    all: split; [exact HI|]. all: split; [reflexivity|].
    all: split; [exact A11|]. all: split; [exact A12|]. all: split; [exact A28|].
    all: split; [first [discriminate | intros _; split; [via2 Hfr2 Hfr1 H20 | via2 Hfr2 Hfr1 H19]] |].
    all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
    all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
    all: intros r Hr; rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
         rewrite (Hfr1 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity); reflexivity.
  - (* [comment removed for export] *)
    destruct (HC eq_refl) as [A22 A21].
    destruct (cmp_loop 33 R1 m ms sv 0 cur HI
                ltac:(via1 Hfr1 H14) ltac:(rewrite A21; f_equal; lia) A22 ltac:(via1 Hfr1 H9)
                ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31)
                ltac:(lia) ltac:(reflexivity) ltac:(change (Z.of_nat 33) with 33; lia) ltac:(lia))
      as (R2 & Hms2 & B26 & Hfr2).
    pose proof (lm_cmp_loop_bound 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258) ltac:(lia)
                  ltac:(replace (strstart + 258 - (strstart + 0 + 2)) with 256 by lia; reflexivity)) as Hsc'.
    replace (strstart + 2) with (strstart + 0 + 2) by lia. replace (cur + 2) with (cur + 0 + 2) by lia.
    set (scan' := lm_cmp_loop 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258)) in *.
    replace (258 - (strstart + 258 - scan')) with (scan' - strstart) by lia.
    cbn zeta in Hms2, B26.
    assert (Hfr21 : forall r : reg, reg_in r [1; 18; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R2 r = getr regs r).
    { intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
    destruct (x1_step R2 m best (scan' - strstart) ltac:(via1 Hfr21 H5)
                ltac:(rewrite B26; f_equal; lia) ltac:(via1 Hfr21 H12) ltac:(via1 Hfr21 H8) ltac:(lia) ltac:(lia))
      as (R3 & Hms3 & C21 & Hfr3).
    assert (Hfr31 : forall r : reg, reg_in r [1; 18; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R3 r = getr regs r).
    { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr21. exact Hr. }
    destruct (Z.ltb_spec best (scan' - strstart)) as [Cb|Cb]; cbn [andb negb] in Hms3, C21 |- *.
    + (* [comment removed for export] *)
      rewrite ?set_ms_twice.
      destruct (x2_step R3 m ms sv cur (scan' - strstart) nice HI
                  ltac:(via1 Hfr31 H10) ltac:(via1 Hfr31 H11) (C21 eq_refl) ltac:(via1 Hfr31 H16)
                  ltac:(via1 Hfr31 H15) ltac:(via1 Hfr31 H14) ltac:(lia) ltac:(lia) Hnice0)
        as (R4 & Hms4 & D12 & DE & Hfr4).
      set (m2 := wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) in *.
      pose proof (LINV_write_ms m ms sv cur HI) as HI2. fold m2 in HI2.
      assert (Hfr41 : forall r : reg, reg_in r [1; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr regs r).
      { intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
        apply Hfr31. eapply reg_in_sub; [| exact Hr]; reflexivity. }
      pose proof (Hwb (strstart + (scan' - strstart)) ltac:(lia)) as Hr1.
      pose proof (Hwb (strstart + (scan' - strstart) - 1) ltac:(lia)) as Hr2.
      destruct (Z.leb_spec nice (scan' - strstart)) as [Cn|Cn]; cbn [andb negb] in Hms4, D12, DE |- *.
      * (* [comment removed for export] *)
        cbv beta iota zeta.
        exists R4, m2, cur.
        split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]] |].
        split; [exact HI2|]. split; [reflexivity|].
        split; [via1 Hfr41 H11|]. split; [exact D12|]. split; [via1 Hfr41 H28|].
        split; [discriminate|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [discriminate|].
        intros r Hr; apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
      * (* [comment removed for export] *)
        destruct (DE eq_refl) as [D19 D20].
        cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
        destruct (next_step R4 m2 cur sv cur chain limit (scan' - strstart) HI2
                    ltac:(via1 Hfr41 H11) ltac:(via1 Hfr41 H6) ltac:(via1 Hfr41 H7) ltac:(via1 Hfr41 H17)
                    ltac:(via1 Hfr41 H28) D12 ltac:(via1 Hfr41 H15) ltac:(lia) Hch Hlim ltac:(lia))
          as (R5 & Hms5 & E11 & E28 & E12 & Hfr5).
                destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
          [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E12 |- *; cbv beta iota zeta.
        all: exists R5, m2, cur.
        all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | eapply msteps_trans; [exact Hms4 | exact Hms5]]]] |].
        all: split; [exact HI2|]. all: split; [reflexivity|].
        all: split; [exact E11|]. all: split; [exact E12|]. all: split; [exact E28|].
        all: split; [first [discriminate | intros _; split; [via1 Hfr5 D20 | via1 Hfr5 D19]] |].
        all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
        all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
        all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
             apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
    + (* [comment removed for export] *)
      cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
      destruct (next_step R3 m ms sv cur chain limit best HI
                  ltac:(via1 Hfr31 H11) ltac:(via1 Hfr31 H6) ltac:(via1 Hfr31 H7) ltac:(via1 Hfr31 H17)
                  ltac:(via1 Hfr31 H28) ltac:(via1 Hfr31 H12) ltac:(via1 Hfr31 H15) ltac:(lia) Hch Hlim ltac:(lia))
        as (R5 & Hms5 & E11 & E28 & E12 & Hfr5).
            destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
        [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E12 |- *; cbv beta iota zeta.
      all: exists R5, m, ms.
      all: split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms5]]] |].
      all: split; [exact HI|]. all: split; [reflexivity|].
      all: split; [exact E11|]. all: split; [exact E12|]. all: split; [exact E28|].
      all: split; [first [discriminate | intros _; split; [via2 Hfr5 Hfr31 H20 | via2 Hfr5 Hfr31 H19]] |].
      all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
      all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
      all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
           apply Hfr31; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma chain_loop : forall n regs m ms sv cur best chain se se1 nice limit,
  LINV m ms sv ->
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 12 = zw best -> getr regs 28 = zw (szwrap 32 chain) ->
  getr regs 13 = zw W -> getr regs 14 = zw (W + strstart) -> getr regs 5 = zw (W + strstart + 258) ->
  getr regs 20 = zw se -> getr regs 19 = zw se1 -> getr regs 7 = zw PV -> getr regs 6 = zw (ds_w_mask ds) ->
  getr regs 17 = zw limit -> getr regs 16 = zw nice -> getr regs 15 = zw (ds_lookahead ds) ->
  getr regs 29 = zw (Z.lxor W (-1)) -> getr regs 30 = zw (-1) -> getr regs 31 = zw (-3) ->
  getr regs 8 = zw 1 -> getr regs 9 = zw 250 ->
  1 <= cur -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= nice <= 258 -> 0 <= limit < 2 ^ 31 -> (if chain =? 0 then 4294967296 else chain) <= Z.of_nat n ->
  Forall (fun c => 0 <= c < strstart) (lm_curs n (set_match_start ds ms) cur chain best nice limit se1 se) ->
  let '(s', best') := longest_match_loop n (set_match_start ds ms) cur chain best nice limit se1 se in
  exists R m' ms',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_longest_match + 0x12c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_longest_match + 0x35c)) : word) m' s6u_rom)
    /\ LINV m' ms' sv /\ s' = set_match_start ds ms'
    /\ getr R 12 = zw (clampv best') /\ 0 <= best' <= 258
    /\ (forall r : reg, reg_in r trip_clob = false -> getr R r = getr regs r).
Proof using HPV HPV2 HS HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hprev Hsp Hstr Hwin Hwm pb_get wb_get wb_neI.
  induction n as [|n IH]; intros regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19
    H7 H6 H17 H16 H15 H29 H30 H31 H8 H9 Hcur1 Hbest Hch Hse Hse1 Hnice0 Hlim Hfuel Hcurs; [destruct (lm_fuel_pos chain ltac:(lia) Hfuel)|].
  cbn [lm_curs] in Hcurs. pose proof (Forall_inv Hcurs) as Hcur. cbn beta in Hcur.
  pose proof (Forall_inv_tail Hcurs) as Hcurs'. clear Hcurs.
  pose proof (trip regs m ms sv cur best chain se se1 nice limit HI H10 H11 H12 H28 H13 H14 H5 H20 H19
                H7 H6 H17 H16 H15 H29 H30 H31 H8 H9 ltac:(lia) Hbest Hch Hse Hse1 Hnice0 Hlim) as HT.
  cbn [longest_match_loop]. revert HT Hcurs'.
  destruct (longest_match_body (set_match_start ds ms) cur chain best nice limit se1 se)
    as [[[[[[s1 b1] se1'] se'] cur'] ch'] cont].
  intros HT Hcurs'.
  destruct HT as (R1 & m1 & ms1 & Hms1 & HI1 & -> & A11 & A12 & A28 & ASE & Hb1 & Hse' & Hse1' & Hcur'0 & Hch' & Hfr1).
  destruct cont.
  - specialize (Hch' eq_refl). destruct (ASE eq_refl) as [A20 A19].
    specialize (IH R1 m1 ms1 sv cur' b1 ch' se' se1' nice limit HI1
                  ltac:(via1 Hfr1 H10) A11 A12 A28 ltac:(via1 Hfr1 H13) ltac:(via1 Hfr1 H14) ltac:(via1 Hfr1 H5)
                  A20 A19 ltac:(via1 Hfr1 H7) ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H16)
                  ltac:(via1 Hfr1 H15) ltac:(via1 Hfr1 H29) ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H31)
                  ltac:(via1 Hfr1 H8) ltac:(via1 Hfr1 H9)
                  ltac:(lia) Hb1 ltac:(lia) Hse' Hse1' Hnice0 Hlim
                  (lm_fuel_next chain ch' n Hch ltac:(lia) ltac:(lia) Hfuel) Hcurs').
    destruct (longest_match_loop n (set_match_start ds ms1) cur' ch' b1 nice limit se1' se') as [s' best'].
    destruct IH as (R2 & m2 & ms2 & Hms2 & HI2 & -> & B12 & Hb2 & Hfr2).
    exists R2, m2, ms2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2] |].
    split; [exact HI2|]. split; [reflexivity|]. split; [exact B12|]. split; [exact Hb2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1, m1, ms1. split; [exact Hms1|]. split; [exact HI1|]. split; [reflexivity|].
    split; [exact A12|]. split; [exact Hb1|]. exact Hfr1.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                 LINV_init's cell sweep (its `all: try ..` tactic, word for word), applied one goal per sentence *)
Local Ltac cw_sweep :=
  try (repeat (first [ apply cell_write_same; lia
                     | apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia) ])).

Lemma LINV_init : forall sv, LINV (m_pro sv) (ds_match_start ds) sv.
Proof using HS Hchain Hdisj_spS Hgood Hlook Hmap_S Hmap_sp Hsc Hsp.
  intros sv. unfold LINV, m_pro, ds6u_SIZE in *.
  replace (sp - 112 + 104) with (sp + -8) by lia. replace (sp - 112 + 96) with (sp + -16) by lia.
  replace (sp - 112 + 88) with (sp + -24) by lia. replace (sp - 112 + 80) with (sp + -32) by lia.
  replace (sp - 112 + 72) with (sp + -40) by lia. replace (sp - 112 + 64) with (sp + -48) by lia.
  replace (sp - 112 + 56) with (sp + -56) by lia. replace (sp - 112 + 48) with (sp + -64) by lia.
  replace (sp - 112 + 40) with (sp + -72) by lia. replace (sp - 112 + 32) with (sp + -80) by lia.
  replace (sp - 112 + 24) with (sp + -88) by lia. replace (sp - 112 + 16) with (sp + -96) by lia.
  replace (sp - 112 + 8) with (sp + -104) by lia.
  split; [|split].
  - do 13 (apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try lia; [| unfold LF; apply sub_franges_here; cbn; lia]).
    apply agree_out_refl.
  - do 13 (apply cell_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia)).
    exact (ds6u_match_start _ _ _ _ Hsc).
  - repeat match goal with |- _ /\ _ => split end.
    (*                 the sweep one goal per sentence, last goal first (16 goals, count       ld2; 3 left as before) *)
    16: cw_sweep. 15: cw_sweep. 14: cw_sweep. 13: cw_sweep. 12: cw_sweep. 11: cw_sweep. 10: cw_sweep. 9: cw_sweep.
    8: cw_sweep. 7: cw_sweep. 6: cw_sweep. 5: cw_sweep. 4: cw_sweep. 3: cw_sweep. 2: cw_sweep. 1: cw_sweep.
    + do 13 apply mapped_wbytes. exact Hmap_sp.
    + do 13 apply mapped_wbytes. exact Hmap_S.
    + intros x Hx. do 13 apply wbytes_grows. exact Hx.
Qed.

Lemma ds6u_final : forall m' ms', agree_out LF mem m' -> cell s6u_segs m' (S + 176) 4 ms' ->
  ds6u_scalars m' S p (set_match_start ds ms').
Proof using HPV HS Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hsc Hstr Hwm.
  intros m' ms' Hag Hc. unfold ds6u_scalars, ds6u_SIZE in *.
  refine (fields_agree_field s6u_segs LF mem m' S ds6u_layout (ds6u_vals ds p S) ds6u_SIZE 28 176 4%nat ms'
           Hsc eq_refl ltac:(vm_compute; reflexivity) ds6u_layout_within Hag _ Hc ltac:(lia)
           ltac:(unfold ds6u_SIZE; lia)).
  unfold LF, ds6u_SIZE. cbn [in_franges]. intros x Hx HxS. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lmatch_clob : list reg :=
  [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(* lm_visited starts with cur, whatever the fuel *)
Lemma lm_visited_hd : forall s cur, exists l, lm_visited s cur = cur :: l.
Proof using .
  intros s cur. unfold lm_visited. cbv zeta.
  match goal with |- exists l, lm_curs ?n _ _ _ _ _ _ _ _ = _ => destruct n; eexists; reflexivity end.
Qed.

Theorem longest_match_correct : forall regs cur,
  reg_get regs 1 = ra -> reg_get regs 2 = zw sp -> reg_get regs 10 = zw S -> reg_get regs 11 = zw cur ->
  0 <= (if ds_good_match ds <=? ds_prev_length ds
        then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) ->
  1 <= cur < 2 ^ 31 ->
  Forall (fun c => 0 <= c < strstart) (lm_visited ds cur) ->
  exists regs' mem',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_longest_match) : word) mem s6u_rom) (mkst regs' ra mem' s6u_rom)
    /\ reg_get regs' 10 = zw (snd (longest_match ds cur))
    /\ reg_get regs' 2 = zw sp
    /\ reg_get regs' 8 = reg_get regs 8 /\ reg_get regs' 9 = reg_get regs 9
    /\ reg_get regs' 18 = reg_get regs 18 /\ reg_get regs' 19 = reg_get regs 19
    /\ reg_get regs' 20 = reg_get regs 20 /\ reg_get regs' 21 = reg_get regs 21
    /\ reg_get regs' 22 = reg_get regs 22 /\ reg_get regs' 23 = reg_get regs 23
    /\ reg_get regs' 24 = reg_get regs 24 /\ reg_get regs' 25 = reg_get regs 25
    /\ reg_get regs' 26 = reg_get regs 26 /\ reg_get regs' 27 = reg_get regs 27
    /\ (forall r : reg, reg_in r lmatch_clob = false -> getr regs' r = getr regs r)
    /\ ds6u_scalars mem' S p (fst (longest_match ds cur))
    /\ agree_out [(sp - 112, 112); (S + 176, 4)] mem mem'
    /\ (forall x, mem x <> None -> mem' x <> None).
Proof using HPV HPV2 HS HS8 HW Hchain Hdisj_SP Hdisj_SW Hdisj_spP Hdisj_spS Hdisj_spW Hgood Hlook Hmap_S Hmap_sp Hnice Hpl Hprev Hret Hsc Hsp Hstr Hwin Hwm Hwsz pb_get wb_get wb_neI.
  intros regs cur H1 H2 H10 H11 Hch1 Hcur Hvis.
  change (getr regs 1 = ra) in H1. change (getr regs 2 = zw sp) in H2.
  change (getr regs 10 = zw S) in H10. change (getr regs 11 = zw cur) in H11.
  assert (Hst1 : 1 <= strstart).
  { destruct (lm_visited_hd ds cur) as [lv Elv]. pose proof Hvis as Hv. rewrite Elv in Hv.
    apply Forall_inv in Hv. cbn beta in Hv. lia. }
  destruct (prologue_step regs cur H10 H11 H2 ltac:(lia) Hst1)
    as (R1 & Hms1 & A12 & A13 & A14 & A15 & A16 & A17 & A5 & A6 & A7 & A28 & A29 & A30 & A31 & A8 & A9
        & A19 & A20 & A2 & Hfr1).
  pose proof (LINV_init (sv_of regs)) as HI1.
  unfold lm_visited, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL in Hvis. cbv zeta in Hvis.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) in Hvis by lia.
  unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) by lia.
  set (chain := if ds_good_match ds <=? ds_prev_length ds
                then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) in *.
  set (nice := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds) in *.
  set (limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0) in *.
  assert (Hchain' : 0 <= chain < 2 ^ 31).
  { subst chain. destruct (ds_good_match ds <=? ds_prev_length ds); [|lia].
    rewrite Z.shiftr_div_pow2 in * by lia. split; [exact Hch1|].
    apply Z.div_lt_upper_bound; lia. }
  assert (Hnice' : 0 <= nice <= 258) by (subst nice; destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia).
  assert (Hlim' : 0 <= limit < 2 ^ 31) by (subst limit; destruct (Z.ltb_spec (ds_w_size ds - 262) strstart); lia).
  pose proof (Hwb (strstart + ds_prev_length ds) ltac:(lia)) as Hse.
  pose proof (Hwb (strstart + ds_prev_length ds - 1) ltac:(lia)) as Hse1.
  pose proof (chain_loop (lm_fuel chain) R1 _ (ds_match_start ds) _ cur (ds_prev_length ds) chain
                (arr_get w (strstart + ds_prev_length ds)) (arr_get w (strstart + ds_prev_length ds - 1))
                nice limit HI1
                ltac:(via1 Hfr1 H10) ltac:(via1 Hfr1 H11) A12 ltac:(rewrite szwrap32_small by lia; exact A28) A13 A14 A5 A20 A19 A7 A6 A17 A16 A15 A29 A30 A31 A8 A9
                ltac:(lia) Hpl ltac:(lia) Hse Hse1 Hnice' Hlim' (lm_fuel_ge chain ltac:(lia))) as HL.
  rewrite (set_ms_self ds) in HL. specialize (HL Hvis).
  rewrite lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel chain) ds cur chain (ds_prev_length ds) nice limit
              (arr_get w (strstart + ds_prev_length ds - 1)) (arr_get w (strstart + ds_prev_length ds)))
    as [s' best'].
  destruct HL as (R2 & m2 & ms2 & Hms2 & HI2 & Es' & B12 & Hb2 & Hfr2).
  assert (Hcl : 0 <= clampv best' < 2 ^ 31) by (unfold clampv; destruct (Z.leb_spec best' (ds_lookahead ds)); lia).
  destruct (exit_step R2 m2 ms2 (sv_of regs) (clampv best') HI2 (sv_of_ok regs)
              ltac:(unfold sv_of; cbn [v1]; rewrite H1; reflexivity) B12 ltac:(via1 Hfr2 A2) Hcl)
    as (R3 & Hms3 & C10 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & C2 & Hfr3).
  exists R3, m2. rewrite Es'. rewrite !sms_lookahead.
  split; [eapply msteps_trans; [exact Hms1 | eapply msteps_trans; [exact Hms2 | exact Hms3]] |].
  split.
  { change (reg_get R3 10) with (getr R3 10). rewrite C10. unfold clampv.
    destruct (best' <=? ds_lookahead ds); reflexivity. }
  split; [exact C2|].
  unfold sv_of in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27;
    cbn [v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27] in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  rewrite zw_u in C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  split; [exact C8|]. split; [exact C9|]. split; [exact C18|]. split; [exact C19|].
  split; [exact C20|]. split; [exact C21|]. split; [exact C22|]. split; [exact C23|].
  split; [exact C24|]. split; [exact C25|]. split; [exact C26|]. split; [exact C27|].
  split.
  { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
    apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
  destruct HI2 as (Hag2 & Hcms2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgr2).
  split.
  { replace (fst (if best' <=? ds_lookahead ds then (set_match_start ds ms2, best')
                  else (set_match_start ds ms2, ds_lookahead ds))) with (set_match_start ds ms2)
      by (destruct (best' <=? ds_lookahead ds); reflexivity).
    apply ds6u_final; assumption. }
  split; [exact Hag2 | exact Hgr2].
Qed.

End Walk.

(* [comment removed for export] *)
End FXG.
