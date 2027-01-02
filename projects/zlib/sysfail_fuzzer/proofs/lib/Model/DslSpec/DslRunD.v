(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate DslRunD to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

 
 
 
Record DslTargetD (St ptr T H : Type) : Type := mkTargetD {
  dtD_limits : dsl_limits;                                    
  dtD_name : list Z;                                          
  dtD_ops : N;                                                
  dtD_init : T;                                               
  dtD_begin : MD St ptr T H unit;                                    
  dtD_end : MD St ptr T H unit;                                      
  dtD_step : N -> MD St ptr T H Z;                                   
  dtD_kill : Z -> option H -> Z -> MD St ptr T H unit;               
  dtD_serialize : Z -> option H -> Z -> MD St ptr T H (option (list Z))   
}.
Arguments mkTargetD {St ptr T H} _ _ _ _ _ _ _ _ _.
Arguments dtD_limits {St ptr T H} _.  Arguments dtD_name {St ptr T H} _.   Arguments dtD_ops {St ptr T H} _.
Arguments dtD_init {St ptr T H} _.    Arguments dtD_begin {St ptr T H} _.  Arguments dtD_end {St ptr T H} _.
Arguments dtD_step {St ptr T H} _.    Arguments dtD_kill {St ptr T H} _.   Arguments dtD_serialize {St ptr T H} _.

 
 
 

 
Definition fetchZ (prog : list Z) (pc : Z) : Z * Z :=
  if pc <? zlength prog then (znth prog pc, pc + 1) else (0, pc).



Definition hdrZ (prog : list Z) (pc : Z) : Z * Z * Z :=
  let len := zlength prog in
  let '(raw, p1) := fetchZ prog pc in
  let '(lenb, p2) := fetchZ prog p1 in
  let '(flen, p) := (if lenb =? 255 then
                       let '(lo, p3) := fetchZ prog p2 in
                       let '(hi, p4) := fetchZ prog p3 in
                       (lo + 256 * hi, p4)
                     else (lenb, p2)) in
  (raw, p, if flen <=? len - p then p + flen else len).

Section VM.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable dfree : ptr -> Monad.M St unit.                                 
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).    
  Variable tgt : DslTargetD St ptr T H.
  Let L := dtD_limits tgt.
  #[local] Abbreviation dsl_vnote := (DslPrimD.dsl_vnote get_so set_so).
  #[local] Abbreviation emit_raw := (DslPrimD.emit_raw get_so set_so).
  Implicit Types (d : dstate ptr T H).

   
  Definition frame_hdrD : MD T H Z := pureD (fun d =>
    let '(raw, pc', fe') := hdrZ (d_prog d) (d_pc d) in
    (raw, sd_fe (sd_pc (sd_op_off d (d_pc d)) pc') fe')).

   
   
   
  Definition pass_fail (ok : bool) : list Z := if ok then s"pass" else s"FAIL".

   
  Definition alloc_this_repeat d : Z := m32 (d_alloc_n d - d_alloc_base d).

  Definition count_live (hs : list (handle H)) : N := lengthN (filter (fun e => negb (h_kind e =? 0)) hs).
   
  Definition kind_matches_u (hk : Z) (kind : Z) : bool := m32 hk =? kind.

   
  Definition snap_slotD (i : N) : MD T H unit :=
    e <- handle_at i ;;
    if h_kind e =? 0 then ret tt
    else r <- dtD_serialize tgt (h_kind e) (h_p e) (h_n e) ;;
         match r with
         | None =>
             dsl_vnote L (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ (h_kind e) ++ s" ser=-" ++ [10])
         | Some stream =>
             let sr := ser_close L stream in
             dsl_vnote L (s"snap slot=" ++ udecN i ++ s" kind=" ++ sdecZ (h_kind e)
                          ++ s" ser=" ++ udecN (sr_n sr) ++ s"/" ++ hex16 (sr_h sr)
                          ++ (if sr_trunc sr then s" trunc" else []) ++ [10])
         end.

  Definition dsl_snapD : MD T H unit :=
    d <- getD ;;
    dsl_vnote L (s"snap digest=" ++ hex16 (d_digest d) ++ s" steps=" ++ udecZ (d_steps d)
                 ++ s" ok=" ++ udecZ (d_n_ok d) ++ s" err=" ++ udecZ (d_n_liberr d)
                 ++ s" skip=" ++ udecZ (d_n_skip d) ++ s" last=" ++ sdecZ (d_last_rc d)
                 ++ s" live=" ++ udecN (count_live (d_h d)) ++ [10]) ;;;
    _ <- mrep (DSL_HANDLES L) snap_slotD ;;
    ret tt.

  Definition chk_enter : MD T H unit := modify (fun d => sd_n_chk d (d_n_chk d + 1)).
  Definition chk_fail : MD T H unit := modify (fun d => sd_failed (sd_n_fail d (d_n_fail d + 1)) true).

   
  Definition vop_checkD (sub : Z) : MD T H bool :=
    avail <- fr_avail ;;
    let need k := (k <=? avail)%N in
    if sub =? DSL_VOP_DIGEST then
      (if negb (need 8%N) then dsl_vnote L (s"expect digest short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u64 ;; d <- getD ;;
            let ok := want =? d_digest d in
            dsl_vnote L (s"expect digest want=" ++ hex16 want ++ s" got=" ++ hex16 (d_digest d)
                         ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_COUNT then
      (if negb (need 5%N) then dsl_vnote L (s"expect count short FAIL" ++ [10]) ;;; ret false
       else sel <- dsl_u8 ;; want <- dsl_u32 ;; d <- getD ;;
            if 3 <? sel then dsl_vnote L (s"expect count sel=" ++ udecZ sel ++ s" unknown FAIL" ++ [10]) ;;; ret false
            else let got := if sel =? 0 then d_steps d else if sel =? 1 then d_n_ok d
                            else if sel =? 2 then d_n_liberr d else d_n_skip d in
                 let ok := want =? got in
                 dsl_vnote L (s"expect count sel=" ++ udecZ sel ++ s" want=" ++ udecZ want
                              ++ s" got=" ++ udecZ got ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_LAST then
      (if negb (need 1%N) then dsl_vnote L (s"expect last short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u8 ;; d <- getD ;;
            if DSL_NONE <? want then dsl_vnote L (s"expect last want=" ++ udecZ want ++ s" unknown FAIL" ++ [10]) ;;; ret false
            else let ok := want =? d_last_rc d in
                 dsl_vnote L (s"expect last want=" ++ udecZ want ++ s" got=" ++ sdecZ (d_last_rc d)
                              ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_LIVE then
      (if negb (need 2%N) then dsl_vnote L (s"expect live short FAIL" ++ [10]) ;;; ret false
       else kind <- dsl_u8 ;; want <- dsl_u8 ;; d <- getD ;;
            if DSL_KIND_MAX L <? kind then dsl_vnote L (s"expect live kind=" ++ udecZ kind ++ s" range FAIL" ++ [10]) ;;; ret false
            else let got := lengthN (filter (fun e => negb (h_kind e =? 0) &&
                                                      ((kind =? 0) || kind_matches_u (h_kind e) kind)) (d_h d)) in
                 let ok := (Z.to_N want =? got)%N in
                 dsl_vnote L (s"expect live kind=" ++ udecZ kind ++ s" want=" ++ udecZ want
                              ++ s" got=" ++ udecN got ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_SLOT then
      (if negb (need 2%N) then dsl_vnote L (s"expect slot short FAIL" ++ [10]) ;;; ret false
       else slot <- dsl_u8 ;; kind <- dsl_u8 ;;
            if Z.of_N (DSL_HANDLES L) <=? slot then dsl_vnote L (s"expect slot slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]) ;;; ret false
            else e <- handle_at (Z.to_N slot) ;;
                 let ok := kind_matches_u (h_kind e) kind in
                 dsl_vnote L (s"expect slot slot=" ++ udecZ slot ++ s" want=" ++ udecZ kind
                              ++ s" got=" ++ sdecZ (h_kind e) ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else if sub =? DSL_VOP_OBJ then
      (if negb (need 14%N) then dsl_vnote L (s"expect obj short FAIL" ++ [10]) ;;; ret false
       else slot <- dsl_u8 ;; kind <- dsl_u8 ;; want_n <- dsl_u32 ;; want_h <- dsl_u64 ;;
            if Z.of_N (DSL_HANDLES L) <=? slot then dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" range FAIL" ++ [10]) ;;; ret false
            else e <- handle_at (Z.to_N slot) ;;
                 if h_kind e =? 0 then dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" dead FAIL" ++ [10]) ;;; ret false
                 else if negb (kind_matches_u (h_kind e) kind) then
                   dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" want kind=" ++ udecZ kind
                                ++ s" got kind=" ++ sdecZ (h_kind e) ++ s" FAIL" ++ [10]) ;;; ret false
                 else r <- dtD_serialize tgt (h_kind e) (h_p e) (h_n e) ;;
                      match r with
                      | None => dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
                                             ++ s" unsupported FAIL" ++ [10]) ;;; ret false
                      | Some stream =>
                          let sr := ser_close L stream in
                          let ok := ((Z.to_N want_n =? sr_n sr)%N && (want_h =? sr_h sr)) in
                          dsl_vnote L (s"expect obj slot=" ++ udecZ slot ++ s" kind=" ++ udecZ kind
                                       ++ s" want=" ++ udecZ want_n ++ s"/" ++ hex16 want_h
                                       ++ s" got=" ++ udecN (sr_n sr) ++ s"/" ++ hex16 (sr_h sr)
                                       ++ (if sr_trunc sr then s" trunc" else [])
                                       ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok
                      end)
    else if sub =? DSL_VOP_ALLOC then
      (d <- getD ;;
       let got := alloc_this_repeat d in
       if negb (need 4%N) then dsl_vnote L (s"expect alloc short FAIL" ++ [10]) ;;; ret false
       else want <- dsl_u32 ;;
            let ok := want =? got in
            dsl_vnote L (s"expect alloc want=" ++ udecZ want ++ s" got=" ++ udecZ got
                         ++ s" " ++ pass_fail ok ++ [10]) ;;; ret ok)
    else
      dsl_vnote L (s"expect unknown sub=" ++ udecZ sub ++ s" FAIL" ++ [10]) ;;; ret false.

   
  Definition dsl_vopD : MD T H unit :=
    avail <- fr_avail ;;
    if (avail =? 0)%N then
      chk_enter ;;; chk_fail ;;; dsl_vnote L (s"expect short sub=- FAIL" ++ [10])
    else
      sub <- dsl_u8 ;;
      if sub =? DSL_VOP_SNAP then dsl_snapD
      else if sub =? DSL_VOP_ALLOCS then
        (d <- getD ;; dsl_vnote L (s"allocs n=" ++ udecZ (alloc_this_repeat d) ++ [10]))
      else
        chk_enter ;;;
        ok <- vop_checkD sub ;;
        if ok then ret tt else chk_fail.

  

  Definition unreached_stepD : MD T H bool :=
    raw <- frame_hdrD ;;
    d <- getD ;;
    let b := znth (d_prog d) (d_pc d) in
    let hit := (raw =? DSL_OP_VM) && ((d_fe d =? d_pc d) || negb ((b =? DSL_VOP_SNAP) || (b =? DSL_VOP_ALLOCS))) in
    modify (fun d => sd_pc d (d_fe d)) ;;;
    ret hit.

   
  Fixpoint unreached_loopD (fuel : nat) (n : Z) : MD T H Z :=
    d <- getD ;;
    if d_pc d <? zlength (d_prog d) then
      match fuel with
      | O => unrD
      | S f => hit <- unreached_stepD ;; unreached_loopD f (if hit then n + 1 else n)
      end
    else ret n.

  Definition dsl_unreachedD : MD T H unit :=
    d <- getD ;;
    if zlength (d_prog d) <=? d_pc d then ret tt
    else n <- unreached_loopD (length (d_prog d)) 0 ;;
         if n =? 0 then ret tt
         else modify (fun d => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true) ;;;
              d <- getD ;;
              dsl_vnote L (s"expect unreached n=" ++ udecZ n ++ s" budget=" ++ udecZ (d_step_max d) ++ s" FAIL" ++ [10]).

   
   
   

  

  Definition norm_rc (r : Z) : Z := if (r =? DSL_OK) || (r =? DSL_LIBERR) then r else DSL_SKIP.
  Definition accountD (opn : Z) (r : Z) : MD T H unit := modify (fun d =>
    let last := norm_rc r in
    let d := sd_digest (sd_last_rc d last) (fnv_fold (d_digest d) [opn; last]) in
    if last =? DSL_OK then sd_n_ok d (d_n_ok d + 1)
    else if last =? DSL_LIBERR then sd_saw_liberr (sd_n_liberr d (d_n_liberr d + 1)) true
    else sd_n_skip d (d_n_skip d + 1)).

  

  Definition frame_iterD : MD T H unit :=
    raw <- frame_hdrD ;;
    modify (fun d => sd_budget (sd_nbits d 0) (d_budget d + 1)) ;;;
    (if raw =? DSL_OP_VM then dsl_vopD
     else modify (fun d => sd_steps d (d_steps d + 1)) ;;;
          let opn := (Z.to_N raw mod dtD_ops tgt)%N in
          r <- dtD_step tgt opn ;;
          accountD (Z.of_N opn) r) ;;;
    modify (fun d => sd_pc d (d_fe d)).

  Definition loop_live d : bool := (d_pc d <? zlength (d_prog d)) && (d_budget d <? d_step_max d).

  Fixpoint run_framesD (fuel : nat) : MD T H unit :=
    d <- getD ;;
    if loop_live d then
      match fuel with
      | O => unrD                            
      | S f => frame_iterD ;;; run_framesD f
      end
    else ret tt.

   
   
   

  

  Definition clear_kindD (k : Z) : MD T H unit :=
    _ <- mrep (DSL_HANDLES L) (fun i =>
           e <- handle_at i ;;
           if h_kind e =? k then dsl_hclear (dtD_kill tgt) i else ret tt) ;;
    ret tt.
  Fixpoint clear_kinds_descD (k : nat) : MD T H unit :=
    match k with
    | O => ret tt
    | S k' => clear_kindD (Z.of_nat k) ;;; clear_kinds_descD k'
    end.
  Definition teardownD : MD T H unit :=
    clear_kinds_descD (Z.to_nat (DSL_KIND_MAX L)) ;;;
    _ <- mrep (DSL_HANDLES L) (fun i => dsl_hclear (dtD_kill tgt) i) ;;
    ret tt.

  

  Fixpoint free_blocksD (bs : list (ptr * Z)) : MD T H unit :=
    match bs with
    | [] => ret tt
    | (p, _) :: bs' => liftP (dfree p) ;;; free_blocksD bs'
    end.
  Definition arena_releaseD : MD T H unit :=
    d <- getD ;; free_blocksD (d_arena d).

   
  Definition summary_lineD (rep : Z) d : list Z :=
    ltakeN (N.pred (DSL_LINE_MAX L))
      (dtD_name tgt ++ s" rep=" ++ udecZ rep ++ s" steps=" ++ udecZ (d_steps d)
       ++ s" ok=" ++ udecZ (d_n_ok d) ++ s" err=" ++ udecZ (d_n_liberr d)
       ++ s" skip=" ++ udecZ (d_n_skip d) ++ s" chk=" ++ udecZ (d_n_chk d)
       ++ s" fail=" ++ udecZ (d_n_fail d) ++ s" out=" ++ udecZ (d_out_bytes d)
       ++ s" digest=" ++ hex16 (d_digest d) ++ [10]).

  

  Definition fresh_dstate (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z)
             (out : list (list Z)) (sched32 alloc_n : Z) (arena_calls : N) (blocks : list (N * (ptr * Z))) (t : T) : dstate ptr T H :=
    {| d_prog := payload; d_pc := 0; d_op_off := 0; d_fe := 0; d_cfg := config;
       d_repeats := repeats; d_terse := terse; d_step_max := step_max;
       d_budget := 0; d_steps := 0; d_n_ok := 0; d_n_liberr := 0; d_n_skip := 0; d_saw_liberr := false;
       d_last_rc := DSL_NONE; d_n_chk := 0; d_n_fail := 0; d_failed := false; d_alloc_base := alloc_n;
       d_out_bytes := 0; d_out_written := 0; d_digest := fnv_basis; d_out := out; d_rng := seed_of (nth 1%nat config 0);
       d_arena := []; d_live := 0; d_arena_calls := arena_calls; d_h := repeatN (DSL_HANDLES L) h_empty; d_blocks := blocks;
       d_bits := 0; d_nbits := 0; d_sched32 := sched32; d_alloc_n := alloc_n; d_t := t |}.

  

  Definition rinitD (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z) : MD T H unit :=
    d <- getD ;;
    putD (fresh_dstate config payload repeats terse step_max (d_out d) (d_sched32 d) (d_alloc_n d) (d_arena_calls d) (d_blocks d) (d_t d)) ;;;
    dtD_begin tgt.

   
  Definition summaryD (rep : Z) : MD T H unit :=
    modify (fun d => sd_live (sd_arena d []) 0) ;;;
    d <- getD ;;
    emit_raw (summary_lineD rep d).

   
  Definition rbodyD (rep : Z) : MD T H (bool * bool) :=
    d <- getD ;;
    run_framesD (Z.to_nat (d_step_max d - d_budget d)) ;;;
    dsl_unreachedD ;;;
    teardownD ;;;
    dtD_end tgt ;;;
    arena_releaseD ;;;
    summaryD rep ;;;
    d <- getD ;;
    ret (d_failed d, d_saw_liberr d).

  

  Fixpoint run_repeatsD (k : nat) (rep : Z) (config payload : list Z) (repeats : Z) (terse : bool) (step_max : Z)
           (status : Z) (any_failed : bool) : MD T H Z :=
    match k with
    | O => ret (if any_failed then 3 else status)
    | S k' =>
        rinitD config payload repeats terse step_max ;;;
        fs <- rbodyD rep ;;
        let '(failed, saw) := fs in
        run_repeatsD k' (rep + 1) config payload repeats terse step_max status (any_failed || failed)
    end.

  

  Definition init_dstate (bitmap : Z) (config payload : list Z) : dstate ptr T H :=
    fresh_dstate config payload 1 false 0 [] bitmap 0 0%N [] (dtD_init tgt).

  

  Definition target_runD (bitmap : Z) (config payload : list Z) : Monad.M St (Z * Z) :=
    let c0 := nth 0%nat config 0 in
    let repeats := 1 + c0 mod 4 in
    let terse := Z.testbit c0 2 in
    let scale := (c0 / 8) mod 4 in
    let step_max := Z.shiftl (Z.of_N (DSL_STEPS L)) (2 * scale) in
    Monad.mbind (run_repeatsD (Z.to_nat repeats) 0 config payload repeats terse step_max 0 false (init_dstate bitmap config payload))
                (fun p => Monad.mret (fst p, d_alloc_n (snd p))).
End VM.
