(*                         for        (claim                   ,            ,    ,    ): D17b/DU/Tr2/Sp/P_mut_lib.v = the UBSan
   twin of          's                            (md5             ), by                                    the one frame
   import Tr2/PSpFrame -> D17b/DU/Tr2/PSpFrame (hzero from VmCells, zbyte_at from DU/Sp/USpTac, as in DP). No statement
   changed; same names.      no UBSan 11-15 original defines chb, chpc, hkd, hpp, hnn, mscan or the other names here. *)
(*                            , piece                 (RULING    , under       ;     path D17b/DP/Tr2/Sp/P_mut_lib.v): the r2
   twin of the 11-15                        (          , Orig r0b), MODEL PART ONLY, same names, proof lines unchanged.
   KEPT: chb, chpc, chb_range, hkd, hpp, hnn, mscan, mscan_range, nth_error_nth', land_ones64', land15_mod, unsigned_lit8',
   fnv_step_mul', fnv_step_range'', hput_frame, set_nth_split'.
   CUT (      's direction:        owns the dsl_hget / dsl_hput walks,        the dsl_report walk; their r2 statements are
                              etc.): the address definitions P_DSL_HGET, P_HGET_LOOP, P_DSL_REPORT, P_REPORT_LOOP, P_DSL_HPUT,
   P_HPUT_RET, P_FMT_REPORT, P_DSL_NOTE', P_FNV_BASIS_CELL (11-15 l.23-31) and the walks tr_hget_loop, tr_hget, tr_report_loop,
   tr_report, tr_hput1, tr_hput2 (11-15 l.74-199, 212-279, 285-337, 347-407).
   Imports: no image module is needed by the kept part (hzero: DslSpec/VmCells through Tr2/PSpFrame; zbyte_at: DU/Sp/USpTac);
   11-15 PSpFrame -> Tr2/PSpFrame; P_frame_hdr, P_hclear, DUImg, AddrP dropped (used only by the cut walks).
   NOTE:                            (      ) states its own chb, chpc, hkd, hpp, hnn; these are the library's (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ====================================================================== *)
(** ** the inlined dsl_choice byte: one payload byte if pc < frame_end, else 0 *)
(* ====================================================================== *)
Definition chb (v : vmc) (payload : list byte) : Z := if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition chpc (v : vmc) : Z := if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.
Lemma chb_range : forall v payload, 0 <= chb v payload < 256.
Proof. intros v payload. unfold chb. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

(* ====================================================================== *)
(** ** dsl_hget's circular scan over V's handle triples (the model of it) *)
(* ====================================================================== *)
Definition hkd (e : Z * Z * Z) : Z := fst (fst e).
Definition hpp (e : Z * Z * Z) : Z := snd (fst e).
Definition hnn (e : Z * Z * Z) : Z := snd e.

Fixpoint mscan (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let slot := (start + i) mod 16 in
            if hkd (nth (Z.to_nat slot) hs hzero) =? kind then Some slot else mscan k' (i + 1) start kind hs
  end.

Lemma mscan_range : forall k i start kind hs slot, mscan k i start kind hs = Some slot -> 0 <= slot < 16 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind.
Proof.
  induction k as [|k IH]; intros i start kind hs slot H; cbn [mscan] in H; [discriminate|].
  destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((start + i) mod 16)) hs hzero)) kind) as [E|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia| exact E].
  - eapply IH. exact H.
Qed.

Lemma nth_error_nth' {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ====================================================================== *)
(** ** FNV step facts (11-15 used them in the dsl_report walk) *)
(* ====================================================================== *)
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_mul' : forall h b, (Z_to_bv 64 (Z.lxor h b * 1099511628211) : word) = Z_to_bv 64 (DslBytes.fnv_step h b).
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. unfold DslBytes.fnv_prime. rewrite Z.mul_comm. symmetry. apply Z_to_bv_mod64. Qed.
Lemma fnv_step_range'' : forall h b, 0 <= DslBytes.fnv_step h b < 2^64.
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

(** dsl_hput's callee frame (48 bytes at sp-48): s4 s3 s2 s1 s0 ra *)
Definition hput_frame (x20 x19 x18 x9 x8 x1 : word) : list cell := [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Lemma set_nth_split' {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.
