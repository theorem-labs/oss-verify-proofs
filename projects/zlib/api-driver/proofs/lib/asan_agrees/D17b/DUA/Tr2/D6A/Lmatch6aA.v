(*           (                ,    ): the 11-15 image bound literal of `rng RNG` is written in the approved span form
   `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)` (as the r2 imports SendTree6a_1 / LmatchApi6a and BtFrameFk6a) *)
(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan longest_match,           item 3): longest_match on the dsl ASan image, part A of the walk
   for LmatchApi6a.longest_match_run6aF: the premises as one record (LMA), the loop invariant, the kit, and the
   prologue. D6U/Lmatch6u_run's walk, re-run on the ASan code (AddrA.f_longest_match, 2012 bytes): a 144-byte frame
   (ra, s0 - s11 at sp - 8 .. sp - 104, and the spill slots nice / W + 5 / strend at sp - 128 / - 120 / - 112), every
   access to the state, the window and prev behind a shadow check whose byte is 0 over shz0 (ShadowSym.sh_rd). The
   walk runs in the footprint form (          's symexF): each access is placed in one of the record's rng facts by
   symexF_acc_hook0 below.
   r1 (unit-d       , S17): the shadow base's GOT slot and variable (A_SHGOT / A_SHVAR) were typed as decimals
   (       /       , set 16); now numerals computed from the table at build time. The Zify override Local (parts B,
   C, D the same). REPLACE on 62485342. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Lmatch6u_run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import LmatchApi6a.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's read hook (the cell / cells reads) behind ShadowSym's (the shadow bytes) *)
Ltac lma_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | lma_cells_rd ].

(* U's helpers (D6U/Lmatch6u_run, local there) *)
Ltac lma_zw_ifs :=
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b)
  | |- context [if ?a <=? ?b then _ else _] => destruct (Z.leb_spec a b)
  | |- context [if ?a =? ?b then _ else _] => destruct (Z.eqb_spec a b)
  end.
Ltac lma_zw_solve := first [ reflexivity | assumption | f_equal; first [lia | lma_zw_ifs; lia] ].
Ltac lma_szw_small :=
  repeat match goal with
  | |- context [szwrap 32 ?a] =>
      lazymatch a with context [szwrap _ _] => fail | _ => rewrite (szwrap32_small a) by lia end
  end.
Ltac lma_fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
(*           (    , proof only; exported names because lma_div_lia is exported;            's                 edit, credit            ): keep only the Z-arithmetic
   facts before a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
Ltac lma_is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => lma_is_arithZ A; lma_is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Ltac lma_keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif lma_is_arithZ T then fail else clear H
         end.
Ltac lma_div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           lma_keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the shadow of [P, P + n): symex writes a shadow address as P / 2 ^ 3 + SHB (       's TrStored6a.shz_rng_div) *)
Lemma lma_shz_rng_div : forall RNG P n, 0 <= P -> 0 < n -> rng RNG (shadow_of P) (Z.of_nat (nshz P n)) ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold shadow_of, nshz, SHB in H. rewrite !Z.shiftr_div_pow2 in H by lia.
  rewrite Z2Nat.id in H by (Z.div_mod_to_equations; lia). exact H.
Qed.

(** * The premises of longest_match_run6aF, as one record *)
Record LMA (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word)
  : Prop := {
  lma_ret : ret_ok ra;
  lma_sc : ds6a_scalars mem S p ds;
  lma_win : ds6a_windowA mem p ds;
  lma_prev : ds6a_prevA mem p ds;
  lma_wb : forall i, 0 <= i < arr_len (ds_window ds) -> 0 <= arr_get (ds_window ds) i < 256;
  lma_pb : forall i, 0 <= i < arr_len (ds_prev ds) -> 0 <= arr_get (ds_prev ds) i < 65536;
  lma_S : 0 <= S /\ S + ds6a_SIZE <= 2 ^ 63;
  lma_W : 0 < p_window p /\ p_window p + arr_len (ds_window ds) <= 2 ^ 63;
  lma_PV : 0 < p_prev p /\ p_prev p + 2 * arr_len (ds_prev ds) <= 2 ^ 63;
  lma_S8 : S mod 8 = 0;
  lma_PV2 : p_prev p mod 2 = 0;
  lma_dspS : sp <= S \/ S + ds6a_SIZE <= sp - LM_FRAME6a;
  lma_dspW : sp <= p_window p \/ p_window p + arr_len (ds_window ds) <= sp - LM_FRAME6a;
  lma_dspP : sp <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= sp - LM_FRAME6a;
  lma_dSW : S + ds6a_SIZE <= p_window p \/ p_window p + arr_len (ds_window ds) <= S;
  lma_dSP : S + ds6a_SIZE <= p_prev p \/ p_prev p + 2 * arr_len (ds_prev ds) <= S;
  lma_msp : mapped mem (sp - LM_FRAME6a) LM_FRAME6a;
  lma_mS : mapped mem S ds6a_SIZE;
  lma_str : 0 <= ds_strstart ds /\ ds_strstart ds + 258 < arr_len (ds_window ds) /\ arr_len (ds_window ds) <= 2 ^ 31;
  lma_wm : 0 <= ds_w_mask ds < arr_len (ds_prev ds) /\ arr_len (ds_prev ds) <= 2 ^ 31;
  lma_pl : 0 <= ds_prev_length ds <= 258;
  lma_nice : 0 <= ds_nice_match ds <= 258;
  lma_look : 0 <= ds_lookahead ds < 2 ^ 31;
  lma_good : 0 <= ds_good_match ds < 2 ^ 31;
  lma_chain : 0 <= ds_max_chain_length ds < 2 ^ 31;
  lma_wsz : 262 <= ds_w_size ds < 2 ^ 31;
  lma_rt : rt_cellsA mem;
  lma_zS : shz0 s6a_segs mem S ds6a_SIZE;
  lma_zW : shz0 s6a_segs mem (p_window p) (arr_len (ds_window ds));
  lma_zP : shz0 s6a_segs mem (p_prev p) (2 * arr_len (ds_prev ds));
  lma_aS : amem_rng S ds6a_SIZE;
  lma_aW : amem_rng (p_window p) (arr_len (ds_window ds));
  lma_aP : amem_rng (p_prev p) (2 * arr_len (ds_prev ds));
  lma_hi : HIGHMEM_LO <= sp - LM_FRAME6a /\ sp <= 2 ^ 47;
  lma_ri : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
  lma_rf : rng RNG (sp - LM_FRAME6a) LM_FRAME6a;
  lma_rS : rng RNG S ds6a_SIZE;
  lma_rSs : rng RNG (shadow_of S) (Z.of_nat (nshz S ds6a_SIZE));
  lma_rW : rng RNG (p_window p) (arr_len (ds_window ds));
  lma_rWs : rng RNG (shadow_of (p_window p)) (Z.of_nat (nshz (p_window p) (arr_len (ds_window ds))));
  lma_rP : rng RNG (p_prev p) (2 * arr_len (ds_prev ds));
  lma_rPs : rng RNG (shadow_of (p_prev p)) (Z.of_nat (nshz (p_prev p) (2 * arr_len (ds_prev ds)))) }.

(* the saved registers ra, s0 - s11 *)
Record svA : Type := SVA { a1 : Z; a8 : Z; a9 : Z; a18 : Z; a19 : Z; a20 : Z; a21 : Z; a22 : Z;
                           a23 : Z; a24 : Z; a25 : Z; a26 : Z; a27 : Z }.

Definition svA_of (regs : bvmap 5 word) : svA :=
  SVA (bv_unsigned (getr regs 1)) (bv_unsigned (getr regs 8)) (bv_unsigned (getr regs 9))
      (bv_unsigned (getr regs 18)) (bv_unsigned (getr regs 19)) (bv_unsigned (getr regs 20))
      (bv_unsigned (getr regs 21)) (bv_unsigned (getr regs 22)) (bv_unsigned (getr regs 23))
      (bv_unsigned (getr regs 24)) (bv_unsigned (getr regs 25)) (bv_unsigned (getr regs 26))
      (bv_unsigned (getr regs 27)).

Section Walk.
Variables (RNG : footprint) (mem : word -> option byte) (S sp : Z) (p : ds_ptrs) (ds : deflate_state) (ra : word).
Hypothesis HA : LMA RNG mem S sp p ds ra.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation w := (ds_window ds).
Local Abbreviation pv := (ds_prev ds).
Local Abbreviation WL := (arr_len (ds_window ds)).
Local Abbreviation PL := (arr_len (ds_prev ds)).
Local Abbreviation strstart := (ds_strstart ds).
Local Abbreviation strend := (ds_strstart ds + 258).

Let Hret := lma_ret _ _ _ _ _ _ _ HA.
Let Hsc := lma_sc _ _ _ _ _ _ _ HA.
Let Hwin := lma_win _ _ _ _ _ _ _ HA.
Let Hprev := lma_prev _ _ _ _ _ _ _ HA.
Let Hwb := lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := lma_pb _ _ _ _ _ _ _ HA.
Let HS := lma_S _ _ _ _ _ _ _ HA.
Let HW := lma_W _ _ _ _ _ _ _ HA.
Let HPV := lma_PV _ _ _ _ _ _ _ HA.
Let HS8 := lma_S8 _ _ _ _ _ _ _ HA.
Let HPV2 := lma_PV2 _ _ _ _ _ _ _ HA.
Let Hdisj_spS := lma_dspS _ _ _ _ _ _ _ HA.
Let Hdisj_spW := lma_dspW _ _ _ _ _ _ _ HA.
Let Hdisj_spP := lma_dspP _ _ _ _ _ _ _ HA.
Let Hdisj_SW := lma_dSW _ _ _ _ _ _ _ HA.
Let Hdisj_SP := lma_dSP _ _ _ _ _ _ _ HA.
Let Hmap_sp := lma_msp _ _ _ _ _ _ _ HA.
Let Hmap_S := lma_mS _ _ _ _ _ _ _ HA.
Let Hstr := lma_str _ _ _ _ _ _ _ HA.
Let Hwm := lma_wm _ _ _ _ _ _ _ HA.
Let Hpl := lma_pl _ _ _ _ _ _ _ HA.
Let Hnice := lma_nice _ _ _ _ _ _ _ HA.
Let Hlook := lma_look _ _ _ _ _ _ _ HA.
Let Hgood := lma_good _ _ _ _ _ _ _ HA.
Let Hchain := lma_chain _ _ _ _ _ _ _ HA.
Let Hwsz := lma_wsz _ _ _ _ _ _ _ HA.

(** * The loop invariant: the frame and match_start are all that change *)
Definition LFa : franges := [(sp - 144, 144); (S + 176, 4)].
Definition nicev : Z := if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds.

Definition LINVa (m : word -> option byte) (ms : Z) (sv : svA) : Prop :=
  agree_out LFa mem m
  /\ cell s6a_segs m (S + 176) 4 ms
  /\ cell s6a_segs m (sp + -8) 8 (a1 sv) /\ cell s6a_segs m (sp + -16) 8 (a8 sv)
  /\ cell s6a_segs m (sp + -24) 8 (a9 sv) /\ cell s6a_segs m (sp + -32) 8 (a18 sv)
  /\ cell s6a_segs m (sp + -40) 8 (a19 sv) /\ cell s6a_segs m (sp + -48) 8 (a20 sv)
  /\ cell s6a_segs m (sp + -56) 8 (a21 sv) /\ cell s6a_segs m (sp + -64) 8 (a22 sv)
  /\ cell s6a_segs m (sp + -72) 8 (a23 sv) /\ cell s6a_segs m (sp + -80) 8 (a24 sv)
  /\ cell s6a_segs m (sp + -88) 8 (a25 sv) /\ cell s6a_segs m (sp + -96) 8 (a26 sv)
  /\ cell s6a_segs m (sp + -104) 8 (a27 sv)
  /\ cell s6a_segs m (sp + -128) 8 nicev /\ cell s6a_segs m (sp + -120) 8 (W + 5)
  /\ cell s6a_segs m (sp + -112) 8 (W + strstart + 258)
  /\ mapped m (sp - 144) 144 /\ mapped m S ds6a_SIZE
  /\ (forall x, mem x <> None -> m x <> None).

(** * The footprint facts, in the forms the walk's addresses take *)
Lemma HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (lma_ri _ _ _ _ _ _ _ HA). Qed.
Lemma HRF : rng RNG (sp - 144) 144.
Proof. exact (lma_rf _ _ _ _ _ _ _ HA). Qed.
Lemma HRS : rng RNG S 5968.
Proof. exact (lma_rS _ _ _ _ _ _ _ HA). Qed.
Lemma HRW : rng RNG W WL.
Proof. exact (lma_rW _ _ _ _ _ _ _ HA). Qed.
Lemma HRP : rng RNG PV (2 * PL).
Proof. exact (lma_rP _ _ _ _ _ _ _ HA). Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rSs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRWd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + WL - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rWs _ _ _ _ _ _ _ HA)]. Qed.
Lemma HRPd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * PL - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof. apply lma_shz_rng_div; [lia | lia | exact (lma_rPs _ _ _ _ _ _ _ HA)]. Qed.

(* each access of the walk, in its object's rng fact: a shadow byte of the state, the window or prev; the frame; prev;
   the window; the state; else the image (the shadow-base cells) *)
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lma_div_lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_prev p] => acc_div HRPd
      | context [p_window p] => acc_div HRWd
      | _ => acc_div HRSd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF
      | context [p_prev p] => acc_by HRP
      | context [p_window p] => acc_by HRW
      | context [S] => acc_by HRS
      | _ => acc_by HRI
      end
  end.

Let F1 : nat -> Z -> Z := fun f => match f with 0%nat => wb w | _ => pb pv end.
Let HF0 : forall x, 0 <= F1 0%nat x < 256 := fun x => wb_range w x.
Let HF1 : forall x, 0 <= F1 1%nat x < 65536 := fun x => pb_range pv x.
Let wb_get : forall i, 0 <= i < WL -> wb w i = arr_get w i := wb_get w Hwb.
Let pb_get : forall i, 0 <= i < PL -> pb pv i = arr_get pv i := pb_get pv Hpb.

(* the stops: the chain loop's head, the compare loop's head, the length, the match_start store, the chain step, the
   result *)
Definition lmXa : cfg :=
  CFG [(0%nat, 256); (1%nat, 65536)] [] [EVar 1%nat]
      [(addr! (AddrA.f_longest_match + 0x1dc)); (addr! (AddrA.f_longest_match + 0x270));
       (addr! (AddrA.f_longest_match + 0x4f8)); (addr! (AddrA.f_longest_match + 0x518));
       (addr! (AddrA.f_longest_match + 0x55c)); (addr! (AddrA.f_longest_match + 0x61c))]
      [AV (EAdd (EVar 36) (EVar 33)) 0 1 0 (EVar 33);
       AV (EAdd (EAdd (EVar 36) (EVar 33)) (EVar 34)) 0 1 0 (EAdd (EVar 33) (EVar 34));
       AV (EAdd (EVar 36) (EVar 37)) 0 1 0 (EVar 37);
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 34)) 0 1 0 (EAdd (EVar 37) (EVar 34));
       AV (EAdd (EAdd (EVar 36) (EVar 37)) (EVar 46)) 0 1 0 (EAdd (EVar 37) (EVar 46));
       AV (EAdd (EVar 40) (EShl (EAnd (EVar 33) (EVar 41)) 1)) 0 2 1 (EAnd (EVar 33) (EVar 41))].

Local Ltac side_closer :=
  first [ assumption
        | solve [ sh_rd ]
        | solve [ rewrite Z.mod_small by lia; sh_rd ]
        | solve [ symexF_acc ]
        | unfold F1 in *; change (2 ^ 3) with 8 in *;
          first [ solve [ lma_szw_small; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; lia ]
                | solve [ zcond_close ]
                | solve [ symex_read_auto ]
                | solve [ symex_sok_auto ]
                | solve [ symex_store_auto ]
                | solve [ lma_div_lia ] ] ].

(** * The prologue: the frame, the scalars, scan_end / scan_end1, to the chain loop's head *)
Definition pro_clobA : list reg := [2; 5; 6; 7; 8; 9; 10; 12; 13; 14; 15; 16; 17; 18; 21; 23; 24; 28; 29; 30; 31]%bv.

Lemma cell_write_same_atLA : forall M a b (w : nat) v,
  b = a -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v)) a w v.
Proof. intros M a b w0 v -> Ha Hw. apply cell_write_same; assumption. Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_atLA; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac agree_chain :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | rewrite ?length_Z_to_le_bytes;
            repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ] ]);
  apply agree_out_refl.

(* the register goals of a run's end, U's way *)
Local Ltac reg_goals HR Hfr :=
  repeat lazymatch goal with
  | |- getr ?R ?r = _ /\ _ =>
      split; [ let A := fresh "A" in symex_reg HR r as A; unfold F1 in A; rewrite A;
               rewrite ?Lmatch6u_run.lm_limit_eq, ?Lmatch6u_run.lm_chain_eq by lia; rewrite ?wb_get by lia;
               first [ lma_zw_solve | f_equal; ltb_tf; zlit_logic; lia ] |]
  end;
  lma_fr_weak Hfr.

Lemma prologue_stepA : forall regs cur,
  getr regs 10 = zw S -> getr regs 11 = zw cur -> getr regs 2 = zw sp -> 0 <= cur < 2 ^ 31 -> 1 <= strstart ->
  let pl := ds_prev_length ds in
  let mc := ds_max_chain_length ds in
  let chain := if ds_good_match ds <=? pl then Z.shiftr mc 2 else mc in
  let limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0 in
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_longest_match) : word) mem s6a_rom)
           (mkst R ((waddr! (AddrA.f_longest_match + 0x1dc)) : word) M s6a_rom)
    /\ LINVa M (ds_match_start ds) (svA_of regs)
    /\ getr R 5 = zw W /\ getr R 6 = zw (ds_lookahead ds) /\ getr R 7 = zw PV
    /\ getr R 8 = zw (arr_get w (strstart + pl))
    /\ getr R 12 = zw (W + strstart) /\ getr R 13 = zw (S + 176) /\ getr R 14 = zw (W + strstart + 1)
    /\ getr R 17 = zw 2147450880 /\ getr R 18 = zw chain
    /\ getr R 21 = zw ((W + strstart) / 2 ^ 3 + 2147450880)
    /\ getr R 23 = zw ((W + strstart + 1) / 2 ^ 3 + 2147450880)
    /\ getr R 24 = zw 250 /\ getr R 28 = zw (ds_w_mask ds)
    /\ getr R 29 = zw (arr_get w (strstart + pl - 1)) /\ getr R 30 = zw pl /\ getr R 31 = zw limit
    /\ getr R 2 = zw (sp - 144)
    /\ (forall r : reg, reg_in r pro_clobA = false -> getr R r = getr regs r).
Proof.
  intros regs cur H10 H11 H2 Hcur Hst1.
  pose proof (fun j (_ : 0 <= j < WL) => wb_range w j) as Hwr.
  assert (Hcw : cells s6a_segs mem W 1 1 WL (wb w)).
  { intros i Hi. unfold wb. rewrite Z.mod_small by (apply Hwb; lia). exact (Hwin i Hi). }
  pose proof (ds6a_max_chain_length _ _ _ _ Hsc) as F1_. pose proof (ds6a_window _ _ _ _ Hsc) as F2_.
  pose proof (ds6a_strstart _ _ _ _ Hsc) as F3_. pose proof (ds6a_prev_length _ _ _ _ Hsc) as F4_.
  pose proof (ds6a_nice_match _ _ _ _ Hsc) as F5_. pose proof (ds6a_w_size _ _ _ _ Hsc) as F6_.
  pose proof (ds6a_prev _ _ _ _ Hsc) as F7_. pose proof (ds6a_w_mask _ _ _ _ Hsc) as F8_.
  pose proof (ds6a_good_match _ _ _ _ Hsc) as F9_. pose proof (ds6a_lookahead _ _ _ _ Hsc) as F10_.
  destruct (shbase_cells s6a_segs mem (proj1 (lma_rt _ _ _ _ _ _ _ HA))) as (G1 & G2).
  unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2.
  let shgot := eval vm_compute in A_SHGOT in let shvar := eval vm_compute in A_SHVAR in
  assert (G1' : rdn s6a_segs mem (zw (0 + shgot)) 8 = Some (Z_to_le_bytes 8 shvar)) by exact G1;
  assert (G2' : rdn s6a_segs mem (zw (0 + shvar)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.
  pose proof (lma_zS _ _ _ _ _ _ _ HA) as ZS. pose proof (lma_zW _ _ _ _ _ _ _ HA) as ZW.
  pose proof (lma_aS _ _ _ _ _ _ _ HA) as AS. pose proof (lma_aW _ _ _ _ _ _ _ HA) as AW.
  pose proof (lma_hi _ _ _ _ _ _ _ HA) as HHI.
  unfold ds6a_SIZE in *. unfold amem_rng, SHB, HIGHMEM_LO, LM_FRAME6a in AS, AW, HHI.
  pose proof Hmap_sp as Hm1. unfold mapped, LM_FRAME6a in Hm1.
  pose proof Hdisj_spS as DspS. pose proof Hdisj_spW as DspW. unfold LM_FRAME6a in DspS, DspW.
  pose proof Hmap_sp as Hm2. unfold LM_FRAME6a in Hm2.
  pose proof (ds6a_match_start _ _ _ _ Hsc) as Cms.
  clear pb_get Hprev Hpb Hdisj_spP Hdisj_SP HPV2.
  cbn zeta.
  destruct (Z_lt_le_dec (ds_nice_match ds) (ds_lookahead ds)) as [C3|C3];
  [ assert (Enice : nicev = ds_nice_match ds) by (unfold nicev; lma_zw_ifs; lia)
  | assert (Enice : nicev = ds_lookahead ds) by (unfold nicev; lma_zw_ifs; lia) ];
  (let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
   let dirs := lazymatch type of C3 with
               | _ < _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; true])
               | _ => constr:([false; false; false; false; false; false; false; false; false; false; false; false; false])
               end in
   let shvar := eval vm_compute in A_SHVAR in
   symexF s6a_segs lmXa 140%nat dirs
     [RVal (ELit shvar); RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 35); RVal (ELit 0);
      RVal (EVar 36); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 34); RVal (ELit 0);
      RVal (EVar 43); RVal (ELit 0); RVal (ELit 0); RVal (EVar 47); RVal (EVar 40); RVal (ELit 0);
      RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 48); RVal (EVar 44)]
     [(10, EVar 32); (11, EVar 33); (2, EVar 45)]
     [(32%nat, 2 ^ 63); (33%nat, 2 ^ 31); (34%nat, 259); (35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 31);
      (40%nat, 2 ^ 63); (41%nat, 2 ^ 31); (43%nat, 259); (44%nat, 2 ^ 31); (45%nat, 2 ^ 63 + 1);
      (47%nat, 2 ^ 31); (48%nat, 2 ^ 31)]
     NoRegions
     [S; cur; ds_prev_length ds; ds_max_chain_length ds; W; strstart; 0; 0; PV; ds_w_mask ds; 0; ds_nice_match ds;
      ds_lookahead ds; sp; 0; ds_w_size ds; ds_good_match ds] NoVals F1 F0' RNG
     (mkst regs ((waddr! AddrA.f_longest_match) : word) mem s6a_rom) R HR Hfr Hms;
   first
     [ side_closer
     | lazymatch goal with Hms' : mstepsF _ _ _ (mkst ?R' _ ?M _) |- _ =>
         exists R', M; split; [exact Hms'|];
         split;
         [ clear HR Hfr Hms'; repeat match goal with H : inv_ok _ _ _ _ |- _ => clear H end;
           unfold LINVa, LFa; rewrite Enice;
           cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 svA_of];
           split; [agree_chain|];
           repeat match goal with |- _ /\ _ => split end;
           first [ solve [frame_cells]
                 | solve [repeat apply mapped_wbytes; assumption]
                 | intros x Hx; repeat apply wbytes_grows; exact Hx ]
         | reg_goals HR Hfr ]
       end ]).
Qed.

End Walk.
End FXG.
