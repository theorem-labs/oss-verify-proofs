(* [comment removed for export]











 *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From LinuxProcessSemantics.LinuxProcessSem Require Import StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk StreamSim MmapSim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

(* lia: skip the euclidean-division preprocessing in this file. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ----------------------------------------------------------------- *)
(* Value lemmas                                                       *)
(* ----------------------------------------------------------------- *)

Lemma bytes_le_to_Z_4 : forall v : word, (bv_unsigned v < 2^32)%Z ->
  bytes_le_to_Z (word_to_le_bytes 4 v) = bv_unsigned v.
Proof.
  intros v Hv. rewrite bytes_le_N.
  change (2 ^ (8 * Z.of_nat 4))%Z with (2^32)%Z.
  apply Z.mod_small. pose proof (u64_range v). lia.
Qed.

Lemma v_lw_small : forall z, (0 <= z < 2147483648)%Z -> v_lw (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z Hz. unfold v_lw. f_equal. rewrite u_Z2bv by lia.
  apply (bv_swrap_small 32). change (bv_half_modulus 32) with 2147483648%Z. lia.
Qed.

(** [lw] of the all-ones 32-bit pattern gives -1. *)
Lemma v_lw_m1 : v_lw (Z_to_bv 64 4294967295) = Z_to_bv 64 (-1).
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

Lemma c_eq_Z : forall a b : Z, (0 <= a < 2^64)%Z -> (0 <= b < 2^64)%Z ->
  c_eq (Z_to_bv 64 a) (Z_to_bv 64 b) = Z.eqb a b.
Proof. intros a b Ha Hb. unfold c_eq, bv_eqb. rewrite !u_Z2bv by lia. reflexivity. Qed.

Lemma c_eq_refl : forall x : word, c_eq x x = true.
Proof. intros x. unfold c_eq. apply bv_eqb_refl. Qed.

(* ----------------------------------------------------------------- *)
(* Tactics                                                            *)
(* ----------------------------------------------------------------- *)

(* PERF (noncert): rewrite the length fact only where it occurs (a missing
   [rewrite ?l] redex costs a setoid-rewrite traversal of the goal). *)
Ltac zlen :=
  repeat match goal with
         | |- context [length (word_to_le_bytes ?n ?v)] => rewrite (length_N_to_le_bytes n v)
         end;
  cbn [Z.of_nat Pos.of_succ_nat Pos.succ length].
Ltac zsimp := zlen; u_norm.

(** [store_ok] of a slot inside the 144-byte window below the exit-entry sp. *)
Ltac sok_stack SOK :=
  store_ok_peel;
  eapply (store_ok_sub _ _ _ _ 144%nat); [ | exact SOK | | ]; zsimp; lia.

(** [sok_data] (store_ok of a cell in the rw data window) is image-specific: see S6ExitBase / U6ExitBase. *)

(** Peel one disjoint [wbytes] layer off an [rdn] goal. *)
(* [lia] case-splits on every disjunction in context; most peels do not need
   them, so try without first. *)
Ltac clear_disj := repeat match goal with H : _ \/ _ |- _ => clear H end.
Ltac lia_fast := first [ solve [ clear_disj; lia ] | lia ].
(** PERF (noncert 2026-08-28): when both addresses are already spelled
    [Z_to_bv 64 _] (the normal form these walks maintain), peel through
    [rdn_wbytes_out_Z]: ONE arithmetic premise, hence one [lia_fast] call
    per layer instead of three side goals each running [zsimp] (whose
    [u_norm] calls [lia] twice per collapsed projection) and [lia_fast].
    The generic route stays as the fallback. *)
Lemma rdn_wbytes_out_Z : forall segs bs m (zb za : Z) n,
  (0 <= za < 2^64 /\ za + Z.of_nat n <= 2^64 /\ 0 <= zb < 2^64 /\
   zb + Z.of_nat (length bs) <= 2^64 /\
   (za + Z.of_nat n <= zb \/ zb + Z.of_nat (length bs) <= za))%Z ->
  rdn segs (wbytes m (Z_to_bv 64 zb) bs) (Z_to_bv 64 za) n = rdn segs m (Z_to_bv 64 za) n.
Proof.
  intros segs bs m zb za n (Ha & Han & Hb & Hbn & Hd).
  apply rdn_wbytes_out; rewrite ?u_Z2bv by lia; lia.
Qed.
Ltac rdn_peel1 :=   (* rider PEEL: several layers at once first, stopping at a syntactic hit as rdn_solve does; then the previous body *)
  first [ peel_multi ltac:(zlen; lia_fast) true
        | rewrite rdn_wbytes_out_Z by (zlen; lia_fast)
        | rewrite rdn_wbytes_out by (zsimp; lia_fast) ].  (* lia proves the below/above disjunction *)
Ltac rdn_by H := repeat rdn_peel1; exact H.
(** Find the layer that wrote this exact 8-byte cell, or bottom out in THE
    hypothesis about the same (syntactically equal) address.
    NOTE (measured): never let unification compare [rdn segs m A n] against a
    fact about a DIFFERENT or differently-spelled address A' -- on failure of
    A = A', evarconv unfolds [rdn]/[seg_rom] and starts reducing the image's
    hex string: minutes.  Hence no [eassumption] here, and addresses are
    normalized to the hypotheses' exact spelling first ([addr_norm]). *)
Ltac rdn_hyp :=
  match goal with
  | H : rdn _ _ ?a ?n = Some _ |- rdn _ _ ?a ?n = Some _ => exact H
  end.
Ltac rdn_solve :=
  lazymatch goal with
  | |- rdn _ (wbytes _ ?a _) ?b _ = _ =>
      tryif constr_eq a b then (apply rdn_wbytes_hit8; zsimp; lia)
      else (rdn_peel1; rdn_solve)
  | |- _ => rdn_hyp
  end.

(** The [Z_to_bv 64 z'] normal form of [v_addi x i] for an address-like [x]:
    [Z_to_bv 64 (a - b)] / [Z_to_bv 64 (a + b)] / [Z_to_bv 64 a] / other word [x]
    (offsets folded into one numeral). *)
Ltac zbv_target x i :=
  lazymatch x with
  | Z_to_bv 64 (?a - ?b)%Z => let d := eval cbv in (b - i)%Z in constr:(Z_to_bv 64 (a - d))
  | Z_to_bv 64 (?a + ?b)%Z => let d := eval cbv in (b + i)%Z in constr:(Z_to_bv 64 (a + d))
  | Z_to_bv 64 ?a =>
      lazymatch i with
      | Zneg _ => let d := eval cbv in (- i)%Z in constr:(Z_to_bv 64 (a - d))
      | _ => constr:(Z_to_bv 64 (a + i))
      end
  | _ =>
      lazymatch i with
      | Zneg _ => let d := eval cbv in (- i)%Z in constr:(Z_to_bv 64 (bv_unsigned x - d))
      | _ => constr:(Z_to_bv 64 (bv_unsigned x + i))
      end
  end.

(** Normalize a load/store address [v_addi x i] (first occurrence): a CLOSED
    one to its [Z_to_bv 64 z] literal (vm), an open one via [zbv_target]. *)
Ltac addr_norm :=
  match goal with
  | |- context [v_addi ?x ?i] =>
      let e := constr:(v_addi x i) in
      tryif check_closed_term e then wlit_closed e
      else first
        [ rewrite (v_addi_0 x)
        | let t := zbv_target x i in
          replace e with t by (unfold v_addi; u_norm; first [reflexivity | f_equal; lia]) ]
  | _ => idtac
  end.

(** sp := sp +/- k : renormalize the value just written to x2. *)
Ltac sp_renorm :=
  match goal with
  | |- context [regupd _ 2 (v_addi ?x ?i)] =>
      let e := constr:(v_addi x i) in
      first
        [ rewrite (v_addi_0 x)
        | let t := zbv_target x i in
          replace e with t by (unfold v_addi; u_norm; first [reflexivity | f_equal; lia]) ]
  end.

(** Rewrite register reads with the walker's [getr regs r = v] hypotheses. *)
Ltac getr_hyps :=
  repeat match goal with
         | H : getr ?rs ?n = _ |- context [getr ?rs ?n] => rewrite H
         end.
Ltac addr_tac := getr_hyps; unfold v_addi; u_norm; first [reflexivity | f_equal; lia | apply bv_eq; u_norm; lia].
Ltac val_tac := first [reflexivity | assumption | symmetry; assumption].

(** Store with explicit address/value. *)
(* L7 phase 2: pc-first variant first, the previous body (verbatim) as fallback *)
Ltac stepST_old F D aa vv oktac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Store SZ8 _ _ _, _) =>
        eapply step_sd_at with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac | oktac ]
    | decode_any _ = Some (Store SZ4 _ _ _, _) =>
        eapply step_sw_at with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac | oktac ]
    | decode_any _ = Some (Store SZ1 _ _ _, _) =>
        eapply MmapSim.step_sb_at with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac
        | reflexivity | oktac ]
    end
  | step_simpl ].
Ltac stepST_pc F D aa vv oktac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Store SZ8 _ _ _, _) =>
        eapply step_sd_at_pc with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac | oktac | pc_lit_side ]
    | decode_any _ = Some (Store SZ4 _ _ _, _) =>
        eapply step_sw_at_pc with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac | oktac | pc_lit_side ]
    | decode_any _ = Some (Store SZ1 _ _ _, _) =>
        eapply step_sb_at_pc with (a := aa) (v := vv);
        [ exact F | reflexivity | exact D | gres; imm_norm; addr_tac | gres; val_tac
        | reflexivity | oktac | pc_lit_side ]
    end
  | step_simpl ].
Ltac stepST F D aa vv oktac := first [ stepST_pc F D aa vv oktac | stepST_old F D aa vv oktac ].

(** Load (ld / lw / lwu) with explicit bytes/value. *)
(* L7 phase 2: pc-first variant first, the previous body (verbatim) as fallback *)
Ltac stepLD_old F D bsv vv rdtac vtac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Load SZ8 _ _ _ _, _) => eapply step_ld with (bs := bsv) (v := vv)
    | decode_any _ = Some (Load SZ4 true _ _ _, _) => eapply step_lw with (bs := bsv) (v := vv)
    | decode_any _ = Some (Load SZ4 false _ _ _, _) => eapply step_lwu with (bs := bsv) (v := vv)
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; getr_hyps; rdtac | vtac ]
  | step_simpl ]; vnorm.
Ltac stepLD_pc F D bsv vv rdtac vtac :=
  chain_step;
  [ reflexivity
  | lazymatch type of D with
    | decode_any _ = Some (Load SZ8 _ _ _ _, _) => eapply step_ld_pc with (bs := bsv) (v := vv)
    | decode_any _ = Some (Load SZ4 true _ _ _, _) => eapply step_lw_pc with (bs := bsv) (v := vv)
    | decode_any _ = Some (Load SZ4 false _ _ _, _) => eapply step_lwu_pc with (bs := bsv) (v := vv)
    end;
    [ exact F | reflexivity | exact D | gres; imm_norm; getr_hyps; rdtac | vtac | reflexivity | pc_lit_side ]
  | step_simpl ]; vnorm.
Ltac stepLD F D bsv vv rdtac vtac := first [ stepLD_pc F D bsv vv rdtac vtac | stepLD_old F D bsv vv rdtac vtac ].

(** The common case: an 8-byte cell holding [word_to_le_bytes 8 v]. *)
Ltac stepLD8 F D vv := stepLD F D (word_to_le_bytes 8 vv) vv ltac:(addr_norm; rdn_solve) ltac:(apply bytes_le_to_Z_8).

(** lbu with explicit byte. *)
(* L7 phase 2: pc-first variant first, the previous body (verbatim) as fallback *)
Ltac stepLBU_old F D bb rdtac :=
  chain_step;
  [ reflexivity
  | eapply step_lbu with (b := bb);
    [ exact F | reflexivity | exact D | gres; imm_norm; getr_hyps; rdtac ]
  | step_simpl ]; vnorm.
Ltac stepLBU_pc F D bb rdtac :=
  chain_step;
  [ reflexivity
  | eapply step_lbu_pc with (b := bb);
    [ exact F | reflexivity | exact D | gres; imm_norm; getr_hyps; rdtac | reflexivity | pc_lit_side ]
  | step_simpl ]; vnorm.
Ltac stepLBU F D bb rdtac := first [ stepLBU_pc F D bb rdtac | stepLBU_old F D bb rdtac ].

(* ----------------------------------------------------------------- *)
(* Memory predicates shared by the exit-path walks                    *)

(* ----- from RefMemchrB64 (generic part) ----- *)
(** Innermost-first version of [u_norm] (StepTac's rewrites the outermost
    [bv_unsigned (Z_to_bv 64 _)] first, whose range side condition lia
    cannot see through a nested one). *)
Ltac unorm :=
  repeat match goal with
  | |- context [bv_unsigned (Z_to_bv 64 ?z)] =>
      lazymatch z with
      | context [bv_unsigned (Z_to_bv 64 _)] => fail
      | _ => rewrite (u_Z2bv z) by lia
      end
  end.

(** Renormalize the value just written by an [addi]-like step:
    [regupd _ r (v_addi (Z_to_bv 64 x) i)] ~> [regupd _ r (Z_to_bv 64 x')]. *)
Ltac addi_renorm :=
  match goal with
  | |- context [regupd _ _ (v_addi (Z_to_bv 64 ?x) ?i)] =>
      let t := zbv_target (Z_to_bv 64 x) i in
      replace (v_addi (Z_to_bv 64 x) i) with t by (unfold v_addi; unorm; f_equal; lia)
  end.


Lemma rdn_img : forall segs mem (a : Z) (n : nat) (lo hi : Z),
  (forall i, (lo <= i < hi)%Z -> mem (Z_to_bv 64 i) = None) ->
  (lo <= a)%Z -> (a + Z.of_nat n <= hi)%Z -> (0 <= lo)%Z -> (hi < 2^64)%Z ->
  rdn segs mem (Z_to_bv 64 a) n = rdn segs (fun _ => None) (Z_to_bv 64 a) n.
Proof.
  intros segs mem a n lo hi Himg Hlo Hhi H0 H64.
  apply rdn_ext; [u_norm; lia|].
  intros x Hx. revert Hx. u_norm. intros Hx.
  rewrite <- (Z_to_bv_bv_unsigned 64 x). apply Himg. lia.
Qed.

(** [exists bs, rdn SEGS (fun _ => None) (Z_to_bv 64 A) n = Some bs] for a
    CLOSED address: compute. *)
Ltac img_exists :=
  lazymatch goal with |- exists bs, ?l = Some bs =>
    let v := eval vm_compute in l in
    lazymatch v with Some ?bs => exists bs; vm_compute; reflexivity end
  end.

(** Enumerate [k < N] (N a numeral) and solve each instance by [tac]. *)
Ltac enum_nat k N tac :=
  let rec go n := lazymatch n with
    | O => lia
    | S ?m => destruct k as [|k]; [tac | go m]
    end in go N.


(** Fold a [Z_to_bv 64 (a + b)] address in a hypothesis to its numeral. *)
Ltac zaddr H :=
  repeat match type of H with
  | context [Z_to_bv 64 (?a + ?b)%Z] =>
      let c := eval cbv in (a + b)%Z in change (a + b)%Z with c in H
  end.

(** Same, in the goal (only folds to a positive numeral, i.e. closed sums). *)
Ltac zaddr_goal :=
  repeat match goal with
  | |- context [Z_to_bv 64 (?a + ?b)%Z] =>
      let c := eval cbv in (a + b)%Z in
      lazymatch c with
      | Zpos _ => change (a + b)%Z with c
      end
  end.

(* restore the ambient lia preprocessing flag (see top of file) *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
