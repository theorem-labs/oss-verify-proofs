(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require InfLeafA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A20_proof.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope dmd_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MD20 := (MD PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).



Definition operands (d : DS) : (N * N) * DS :=
  let '(lo,d1) := DeflateNewModel.draw d in
  let '(hi,d2) := DeflateNewModel.draw d1 in
  let '(fl,dc) := DeflateNewModel.choice 5 d2 in
  (((Z.to_N (lo + 256 * hi) mod 16385)%N, fl), dc).

Local Lemma draw_cursor d byte dx :
  DeflateNewModel.draw d = (byte,dx) -> dx = sd_pc d (d_pc dx).
Proof.
  unfold DeflateNewModel.draw. destruct (d_fe d <=? d_pc d); intro read;
    injection read as _ <-; destruct d; reflexivity.
Qed.

Lemma operands_cursor d :
  let '(_,_,dc) := operands d in dc = sd_pc d (d_pc dc).
Proof.
  unfold operands,DeflateNewModel.choice.
  destruct (DeflateNewModel.draw d) as (lo & d1) eqn:low.
  destruct (DeflateNewModel.draw d1) as (hi & d2) eqn:high.
  destruct (DeflateNewModel.draw d2) as (fl & dc) eqn:flush.
  transitivity (sd_pc d2 (d_pc dc)); [exact (draw_cursor _ _ _ flush)|].
  rewrite (draw_cursor _ _ _ high) at 1. rewrite (draw_cursor _ _ _ low) at 1. reflexivity.
Qed.

Section Stage.
Context {rc : runConstT} (resv : list (Z * Z)).

Definition after_input (slot : N) (hn : Z) (z : zstrm) (ist : inflate_state) (bytes : list Z) : MD20 Z :=
  ltac:(let body := eval unfold ZArmsGen.op_inf_push in
                    (ZArmsGen.op_inf_push (amallocD resv) afreeD psa_so set_so_psa) in
        lazymatch body with bindD _ ?after =>
          let selected := eval cbv beta iota zeta in (after (Some (slot,hn,z,ist))) in
          lazymatch selected with bindD _ (fun t => if _ then _ else bindD _ ?k) => exact (k bytes) end
        end).

Definition public_call z ist bytes (cap fl : N) hd : MD20 (inflate_state * ZRet * gz_header) :=
  ZHooksD.zliftD (amallocD resv) afreeD ZHooksD.req_fa ZHooksD.G0
    (fun hooks => InflateHead.inflate_hm ivar_16 hooks ist (mkZCall bytes (Z.of_N cap) z)
                   (ZArmsGen.inf_flushes fl) hd).



Lemma public_call_leaf z ist bytes cap fl hd dc s ist' zr hd' dr s' :
  InfLeafA.tleafA (public_call z ist bytes cap fl hd dc s) (ITree.Exc.Ok ((((ist',zr),hd'),dr),s')) ->
  exists g', InflateHead.inflate_hm ivar_16 (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0)
    ist (mkZCall bytes (Z.of_N cap) z) (ZArmsGen.inf_flushes fl) hd
    (ZHooksD.mkG (d_alloc_n dc) (d_sched32 dc) (d_cfg dc) []) = Prog.MRet (((ist',zr),hd'),g').
Proof. intro leaf. unfold public_call in leaf. exact (InfLeafA.zliftD_leafA _ _ _ _ _ _ _ _ _ leaf). Qed.



Definition after_note zr : MD20 Z :=
  let out := zr_output zr in
  let code := zr_rc zr in
  DslZlibDS.zreport psa_so set_so_psa (DslBytes.s "inf_push"%string) code out ;;;
  ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr) ;;;
  ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr) ;;;
  ZArmsGen.report_ihdr psa_so set_so_psa (DslBytes.s "hdr"%string) ;;;
  ZArmsD.keepD (amallocD resv) afreeD DslZlib.K_RAW out ;;;
  retD (if ((code =? Z_OK) || (code =? Z_STREAM_END))%bool then DslState.DSL_OK else DslState.DSL_LIBERR).

Definition report hn (bytes : list Z) (cap fl : N) zr : MD20 Z :=
  DslZlibDS.znote psa_so set_so_psa
    (S_A20_proof.push_line20 (DslZlib.WB_OF hn) (ZArmsGen.inf_flushes fl) (zlength bytes)
                             (Z.of_N cap) (zr_rc zr) (zlength bytes - zr_consumed zr)) ;;;
  after_note zr.

Definition filed_report slot hn ist bytes cap fl (answer : inflate_state * ZRet * gz_header) : MD20 Z :=
  let '(ist',zr,hd') := answer in fun d =>
  report hn bytes cap fl zr (InflatePushResult.file d slot hn (zr_strm zr) ist' (is_head ist) hd').

Theorem after_input_equation slot hn z ist bytes d s :
  let '(cap,fl,dc) := operands d in
  let hd := DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (is_head ist) in
  dc = sd_pc d (d_pc dc) /\ 0 <= Z.of_N cap <= 16384 /\
  Z_NO_FLUSH <= ZArmsGen.inf_flushes fl <= Z_TREES /\
  after_input slot hn z ist bytes d s =
    bindD (public_call z ist bytes cap fl hd) (filed_report slot hn ist bytes cap fl) dc s.
Proof.
  pose proof (operands_cursor d) as cursor.
  let k := constr:(fun cap fl (dc : DS) =>
    bindD (public_call z ist bytes cap fl (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t dc)) (is_head ist)))
      (fun answer => let '(ist',zr,hd') := answer in
        InflatePushResult.store_and_continue (is_head ist) slot hn (zr_strm zr) ist' hd' (report hn bytes cap fl zr)) dc) in
  change (let '(cap,fl,dc) := operands d in
    dc = sd_pc d (d_pc dc) /\ 0 <= Z.of_N cap <= 16384 /\
    Z_NO_FLUSH <= ZArmsGen.inf_flushes fl <= Z_TREES /\
    (let lo := DeflateNewModel.draw d in let hi := DeflateNewModel.draw (snd lo) in
     bindD (DslPrimD.dsl_choice 5) (k (Z.to_N (fst lo + 256 * fst hi) mod 16385)%N) (snd hi) s) =
    bindD (public_call z ist bytes cap fl (DslZlib.hd_lookup (DslZlibS.zt_heads (d_t d)) (is_head ist)))
      (filed_report slot hn ist bytes cap fl) dc s).
  unfold operands in cursor |- *. destruct (DeflateNewModel.draw d) as (lo & d1); cbn [fst snd].
  destruct (DeflateNewModel.draw d1) as (hi & d2); cbn [fst snd].
  rewrite DeflateNewModel.choice_bind.
  destruct (DeflateNewModel.choice 5 d2) as (fl & dc) eqn:choice; cbn [fst snd].
  split; [exact cursor|]. split.
  - split; [apply N2Z.is_nonneg|]. apply Z.lt_succ_r.
    change (Z.of_N (Z.to_N (lo + 256 * hi) mod 16385) < Z.of_N 16385).
    apply N2Z.inj_lt, N.mod_lt; discriminate.
  - split.
    + rewrite <- (N2Z.id fl). apply S_A20_proof.inf_flushes_range.
      split; [apply N2Z.is_nonneg|]. change (Z.of_N fl < Z.of_N 5). apply N2Z.inj_lt.
      unfold DeflateNewModel.choice in choice. destruct (DeflateNewModel.draw d2) as (byte & next).
      injection choice as <- _. apply N.mod_lt; discriminate.
    + rewrite InflatePushResult.store_then_continuation.
      assert (table : d_t dc = d_t d) by exact (f_equal (@d_t _ _ _) cursor).
      now rewrite table.
Qed.
End Stage.
