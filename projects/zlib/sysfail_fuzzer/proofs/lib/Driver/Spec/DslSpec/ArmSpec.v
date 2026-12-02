(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState.    
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio PState KEv ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 



Definition LIBREQ_MAX : Z := 8388640.



Definition hbytes_ok (e : handle zobj) : Prop :=
  forall bs, (h_p e = Some (ZO_raw bs) \/ h_p e = Some (ZO_zbuf bs)) -> Forall (fun b => 0 <= b < 256) bs.
Lemma hbytes_ok_empty : hbytes_ok h_empty.
Proof. intros bs [E|E]; discriminate E. Qed.



Definition ids_ok (bl : list (N * (bptr * Z))) (n : Z) : Prop :=
  Forall (fun x => Z.of_N (fst x) < n) bl /\ List.NoDup (map fst bl).    
Lemma ids_ok_nil n : ids_ok [] n.
Proof. split; constructor. Qed.
Lemma ids_ok_mono bl n n' : ids_ok bl n -> n <= n' -> ids_ok bl n'.
Proof. intros [F D] Hle. split; [| exact D]. eapply Forall_impl; [| exact F]. cbn. intros x Hx. lia. Qed.

Record dinv (d : DS) : Prop := mkDinv {
  di_wf     : vm_wf d;
  di_live   : d_live d = arena_total (d_arena d);
  di_arena  : Forall (fun bt => 16 <= snd bt <= 16 + 65536) (d_arena d);       
  di_h0     : Forall (fun e => h_kind e = 0 -> e = h_empty) (d_h d);      
  di_bytes  : Forall hbytes_ok (d_h d);                                   
  di_ids    : ids_ok (d_blocks d) (d_alloc_n d)                           
}.



 
Definition lib_payload (p : option zobj) : bool :=
  match p with Some (ZO_def _ _) | Some (ZO_inf _ _) | Some (ZO_gz _) => true | _ => false end.   

 
Definition hclr (i : N) (d : DS) : DS := sd_h d (set_nthN i (d_h d) h_empty).
 
Definition LIB_BIG_CAP : Z := 80.    
Record lib_facts (bl : list (N * (bptr * Z))) : Prop := mkLibFacts {
  lf_sizes : Forall (fun b => 1 <= snd (snd b) <= LIBREQ_MAX) bl;
  lf_count : Z.of_nat (length bl) <= LIB_CAP;
  lf_big   : n63X (map snd bl) <= LIB_BIG_CAP }.

 
Definition callerX (X : list (bptr * Z)) : Prop :=
  exists b j, X = [(b, 65536 * 2 ^ Z.of_nat j)] /\ (j <= 10)%nat.

 
Definition QD (X : list (bptr * Z)) (d : DS) : assn PState := QI (held d ++ X) Pdsl.

 
 
 
Definition ARM_NOTES_MAX : Z := 64.           
Definition ARM_OUT_MAX : Z := 239 * ARM_NOTES_MAX.
Definition ARM_TICKS_MAX : Z := 64.           


Definition ARM_OWN_TICKS_S : Z := 34.
Definition ARM_EVICT_MAX_S : Z := 2.
Definition GZCLOSE_TICKS_S : Z := 15.
Lemma arm_budget_S : ARM_OWN_TICKS_S + ARM_EVICT_MAX_S * GZCLOSE_TICKS_S <= ARM_TICKS_MAX.
Proof. cbv. discriminate. Qed.

Record arm_frame (d d' : DS) : Prop := mkArmFrame {
   
  af_prog : d_prog d' = d_prog d;          af_cfg : d_cfg d' = d_cfg d;          af_op_off : d_op_off d' = d_op_off d;   af_fe : d_fe d' = d_fe d;
  af_repeats : d_repeats d' = d_repeats d; af_terse : d_terse d' = d_terse d;    af_step_max : d_step_max d' = d_step_max d;
  af_budget : d_budget d' = d_budget d;    af_steps : d_steps d' = d_steps d;
  af_n_ok : d_n_ok d' = d_n_ok d;          af_n_liberr : d_n_liberr d' = d_n_liberr d;   af_n_skip : d_n_skip d' = d_n_skip d;
  af_saw : d_saw_liberr d' = d_saw_liberr d;   af_last_rc : d_last_rc d' = d_last_rc d;
  af_n_chk : d_n_chk d' = d_n_chk d;       af_n_fail : d_n_fail d' = d_n_fail d; af_failed : d_failed d' = d_failed d;
  af_alloc_base : d_alloc_base d' = d_alloc_base d;   af_sched32 : d_sched32 d' = d_sched32 d;
   
  af_pc : d_pc d <= d_pc d' <= d_fe d;
   
  af_out_bytes : d_out_bytes d <= d_out_bytes d' <= d_out_bytes d + ARM_OUT_MAX;
  af_out_written : d_out_written d <= d_out_written d' <= Z.max (d_out_written d) 262144;
  af_out : exists new, d_out d' = new ++ d_out d;
  

  af_arena : exists new, d_arena d' = new ++ d_arena d;
  af_arena_calls : (d_arena_calls d <= d_arena_calls d')%N;
  af_alloc_n : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ARM_TICKS_MAX
}.



Definition arm_room (d : DS) : Prop :=
  d_pc d <= d_fe d /\ d_alloc_n d + ARM_TICKS_MAX < 2^31 /\ d_out_bytes d + ARM_OUT_MAX < 2^62.

 
Record kill_frame (d d' : DS) : Prop := mkKillFrame {
  kf_eq : d' = sd_blocks d (d_blocks d');
  kf_sub : incl (d_blocks d') (d_blocks d)
}.



Record kill_frame_gz (d d' : DS) : Prop := mkKillFrameGz {
  kg_eq : d' = sd_alloc_n (sd_t (sd_blocks d (d_blocks d'))
                                (zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d'))) (zt_errno (d_t d'))))
                          (d_alloc_n d');
  kg_sub : incl (d_blocks d') (d_blocks d);
  kg_ticks : d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + GZCLOSE_TICKS_S
}.

 
 
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    



Definition gz_runs_ok (s : Z) (d : DS) : Prop :=
  forall slot g, h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU s g.

Section ArmSpec.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr zt zobj unit.    
  

  Variable libinv : DS -> Prop.

  Record arm_model : Prop := mkArmModel {
     
     
    li_vm : forall d d', libinv d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> libinv d';
     
    li_clear : forall d i, libinv d -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false -> libinv (hclr i d);
     
    li_put : forall d i e, libinv d -> nthN i (d_h d) h_empty = h_empty -> lib_payload (h_p e) = false -> h_kind e <> 0 ->
        libinv (sd_h d (set_nthN i (d_h d) e));
     
    li_empty : forall d, libinv d -> Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [];
     
    li_init : forall d, Forall (fun e => lib_payload (h_p e) = false) (d_h d) -> d_blocks d = [] -> libinv d;
     
    li_facts : forall d, dinv d -> libinv d -> lib_facts (d_blocks d);    
     
     
    am_specP : forall (k : N) (d : DS) (X : list bptr),
        (k < 59)%N -> k <> 27%N -> ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
        ((28 <= k)%N -> SysState.sys_wf (zt_sys (d_t d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
        ((k = 58)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d)) ->
        (1 <= d_steps d /\ d_steps d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX
         /\ gz_runs_ok (d_steps d - 1) d) ->
        dinv d -> libinv d -> arm_room d ->
        mspecP (GI (dheld d ++ X)) (zstepD k d)
               (fun r s mo => let '(rc, d') := r in GI (dheld d' ++ X) s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2
                                                   /\ gz_runs_ok (d_steps d) d');
    

    am_live : forall (k : N) (d : DS) (X : list (bptr * Z)),
        (k < 59)%N -> k <> 27%N -> ((28 <= k)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX) ->
        ((28 <= k)%N -> SysState.sys_wf (zt_sys (d_t d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (d_t d))) ->
        ((k = 58)%N -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.GzModeTie.gz_mode_tie (d_h d)) ->
        (1 <= d_steps d /\ d_steps d <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.GZ_STEPS_MAX
         /\ gz_runs_ok (d_steps d - 1) d) ->
        dinv d -> libinv d -> arm_room d -> callerX X ->
        mspecL LBUDGET (QD X d) (zstepD k d)
               (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinv d' /\ arm_frame d d' /\ 0 <= rc <= 2
                                                   /\ gz_runs_ok (d_steps d) d');
    

    ak_specP_def : forall z ds (d : DS) (X : list bptr) i, dinv d -> libinv d ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        mspecP (GI (dheld d ++ X)) (zkill_def z ds (hclr i d))
               (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_live_def : forall z ds (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        mspecL LBUDGET (QD X d) (zkill_def z ds (hclr i d))
               (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_specP_inf : forall z st (d : DS) (X : list bptr) i, dinv d -> libinv d ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        mspecP (GI (dheld d ++ X)) (zkill_inf z st (hclr i d))
               (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    ak_live_inf : forall z st (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> callerX X ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        mspecL LBUDGET (QD X d) (zkill_inf z st (hclr i d))
               (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame (hclr i d) (snd r));
    

    ak_specP_gz : forall g (d : DS) (X : list bptr) i, dinv d -> libinv d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
        mspecP (GI (dheld d ++ X)) (zkill_gz g (hclr i d))
               (fun r s mo => GI (dheld (snd r) ++ X) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame_gz (hclr i d) (snd r));
    ak_live_gz : forall g (d : DS) (X : list (bptr * Z)) i, dinv d -> libinv d -> d_alloc_n d + GZCLOSE_TICKS_S < 2^31 ->
        callerX X ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
        mspecL LBUDGET (QD X d) (zkill_gz g (hclr i d))
               (fun r s mo => QD X (snd r) s mo /\ dinv (snd r) /\ libinv (snd r) /\ kill_frame_gz (hclr i d) (snd r))
  }.
End ArmSpec.



Definition LI_ZT_ES_law (libinv : DS -> Prop) : Prop :=
  forall (d : DS) (s : SysState.sysS) (e : Z), libinv d -> libinv (sd_t d (zt_set_errno (zt_set_sys (d_t d) s) e)).
