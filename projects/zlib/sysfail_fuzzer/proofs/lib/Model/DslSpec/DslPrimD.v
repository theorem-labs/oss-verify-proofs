(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export DslMonad.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad STree Malloc Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

 
 
Definition byte_of (b : Z) : Z := Z.land b 255.
Lemma byte_of_range b : 0 <= byte_of b < 256.
Proof. unfold byte_of. split; [apply Z.land_nonneg; right; lia|]. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.
Lemma byte_of_id b : 0 <= b < 256 -> byte_of b = b.
Proof. intros Hb. unfold byte_of. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma map_byte_of_id l : Forall (fun b => 0 <= b < 256) l -> map byte_of l = l.
Proof. intros H. induction H as [|b l Hb H IH]; [reflexivity| cbn; rewrite (byte_of_id b Hb), IH; reflexivity]. Qed.
Lemma map_byte_of_bytes l : Forall (fun b => 0 <= b < 256) (map byte_of l).
Proof. induction l as [|b l IH]; cbn; constructor; [apply byte_of_range| exact IH]. Qed.

Section MonadNames.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Definition ret {A} (a : A) : MD T H A := retD a.
  Definition bind {A B} (m : MD T H A) (f : A -> MD T H B) : MD T H B := bindD m f.
  Definition modify (f : dstate ptr T H -> dstate ptr T H) : MD T H unit := modifyD f.
  


  Fixpoint mfor {A B} (l : list A) (f : A -> MD T H B) : MD T H (list B) :=
    match l with
    | [] => ret []
    | x :: t => y <- f x ;; ys <- mfor t f ;; ret (y :: ys)
    end.
  Fixpoint mrep_aux {A} (k : nat) (i : N) (f : N -> MD T H A) (acc : list A) : MD T H (list A) :=
    match k with
    | O => ret (rev' acc)
    | S k' => y <- f i ;; mrep_aux k' (N.succ i) f (y :: acc)
    end.
   
  Definition mrep {A} (n : N) (f : N -> MD T H A) : MD T H (list A) := mrep_aux (N.to_nat n) 0 f [].
End MonadNames.

 
 
 
Section Cursor.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

   
  Definition dsl_u8 : MD T H Z := pureD (fun d =>
    if d_fe d <=? d_pc d then (0, d) else (znth (d_prog d) (d_pc d), sd_pc d (d_pc d + 1))).

  Definition dsl_u16 : MD T H Z := a <- dsl_u8 ;; b <- dsl_u8 ;; ret (a + 256 * b).
  Definition dsl_u32 : MD T H Z := a <- dsl_u16 ;; b <- dsl_u16 ;; ret (a + 65536 * b).
  Definition dsl_u64 : MD T H Z := lo <- dsl_u32 ;; hi <- dsl_u32 ;; ret (lo + 4294967296 * hi).

   
  Definition dsl_flag : MD T H bool :=
    d <- getD ;;
    (if d_nbits d =? 0 then (b <- dsl_u8 ;; modify (fun d => sd_nbits (sd_bits d b) 8)) else ret tt) ;;;
    pureD (fun d => (Z.odd (d_bits d), sd_nbits (sd_bits d (Z.shiftr (d_bits d) 1)) (d_nbits d - 1))).

   
  Definition dsl_choice (n : N) : MD T H N :=
    b <- dsl_u8 ;; ret (if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N).

   
  Definition dsl_bounded (cap : N) : MD T H N :=
    x <- dsl_u16 ;;
    let cap' := if (DSL_BUF_MAX L <? cap)%N then DSL_BUF_MAX L else cap in
    ret (Z.to_N x mod (cap' + 1))%N.

  

  Definition dsl_take (cap : N) : MD T H (list Z) :=
    want <- dsl_bounded cap ;;
    pureD (fun d =>
      let avail := d_fe d - d_pc d in
      let w := if avail <? Z.of_N want then avail else Z.of_N want in
      let w := if w <? 0 then 0 else w in
      (zslice (d_pc d) (d_pc d + w) (d_prog d), sd_pc d (d_pc d + w))).

   
  Definition fr_avail : MD T H N := pureD (fun d => (Z.to_N (d_fe d - d_pc d), d)).
  Definition get_cfg : MD T H (list Z) := pureD (fun d => (d_cfg d, d)).
End Cursor.

 
 
 
Section Filler.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Definition dsl_rand : MD T H Z := pureD (fun d : dstate ptr T H =>
    let x := xorshift_next (d_rng d) in (m64 (x * rand_mult), sd_rng d x)).
  Definition dsl_fill (n : N) : MD T H (list Z) := pureD (fun d : dstate ptr T H =>
    let '(bs, x) := fill_bytes (N.to_nat n) (d_rng d) [] in (bs, sd_rng d x)).
End Filler.

 
 
 
Section Arena.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable dmalloc : Z -> Monad.M St (option ptr).       
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

  

  Definition dsl_zalloc (n : N) : MD T H bool :=
    d <- getD ;;
    if (DSL_BUF_MAX L <? n)%N then ret false
    else let total := (DSL_ARENA_HDR L + n)%N in
         if (DSL_LIVE_MAX L <? Z.to_N (d_live d) + total)%N then ret false
         else r <- liftP (dmalloc (Z.of_N total)) ;;
              match r with
              | None => unrD
              | Some p => modify (fun d => sd_arena_calls (sd_live (sd_arena d ((p, Z.of_N total) :: d_arena d))
                                                                (d_live d + Z.of_N total)) (N.succ (d_arena_calls d))) ;;;
                          ret true
              end.

   
  Definition arena_top d : option ptr := match d_arena d with [] => None | (p, _) :: _ => Some p end.

   
  

  Definition dsl_dup (p : list Z) (extra : N) : MD T H (option (list Z)) :=
    let n := lengthN p in
    if ((DSL_BUF_MAX L <? n) || (DSL_BUF_MAX L <? extra) || (DSL_BUF_MAX L <? n + extra))%N%bool
    then ret None
    else ok <- dsl_zalloc (n + extra) ;;
         ret (if ok then Some (map byte_of p ++ repeatN extra 0) else None).

   
  Definition dsl_cstr (cap : N) : MD T H (option (list Z)) := p <- dsl_take L cap ;; dsl_dup p 1.

   
  Definition dsl_buf (cap : N) : MD T H (option (list Z)) :=
    n <- dsl_bounded L cap ;;
    ok <- dsl_zalloc (if (n =? 0)%N then 1%N else n) ;;
    if ok then (bs <- dsl_fill n ;; ret (Some bs)) else ret None.

  Definition get_live : MD T H N := pureD (fun d => (Z.to_N (d_live d), d)).
End Arena.

 
 
 
Section Output.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).    
  Variable L : dsl_limits.
  Implicit Types (d : dstate ptr T H).

   
  Definition emitD (bs : list Z) : MD T H unit := liftP (stdout_fwritex get_so set_so bs).

  Definition dsl_fold (bs : list Z) : MD T H unit := modify (fun d => sd_digest d (fnv_fold (d_digest d) bs)).

  

  Definition note_clip (line : list Z) : list Z := ltakeN (N.pred (DSL_LINE_MAX L)) line.

  Definition dsl_vnote_v (fold : bool) (line : list Z) : MD T H unit :=
    let l := note_clip line in
    let n := zlength l in
    d <- getD ;;
    modify (fun d => sd_digest (sd_out_bytes d (d_out_bytes d + n)) (if fold then fnv_fold (d_digest d) l else d_digest d)) ;;;
    if d_terse d then ret tt
    else if Z.of_N (DSL_OUT_MAX L) <? d_out_written d + n then ret tt
    else modify (fun d => sd_out (sd_out_written d (d_out_written d + n)) (l :: d_out d)) ;;; emitD l.

  Definition dsl_note (line : list Z) : MD T H unit := dsl_vnote_v true line.
  Definition dsl_vnote (line : list Z) : MD T H unit := dsl_vnote_v false line.
   
  Definition dsl_report (what : list Z) (rc : Z) (p : list Z) : MD T H unit := dsl_note (report_line what rc p).

   
  Definition emit_raw (bs : list Z) : MD T H unit := modify (fun d => sd_out d (bs :: d_out d)) ;;; emitD bs.
End Output.

 
 
 
Section Schedule.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
   
  Definition aef_alloc_deny : MD T H bool := pureD (fun d : dstate ptr T H =>
    let i := d_alloc_n d in (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) i, sd_alloc_n d (m32 (i + 1)))).
  Definition aef_alloc_count : MD T H Z := pureD (fun d : dstate ptr T H => (d_alloc_n d, d)).
  Definition tget : MD T H T := pureD (fun d : dstate ptr T H => (d_t d, d)).
  Definition tput (t : T) : MD T H unit := modify (fun d : dstate ptr T H => sd_t d t).
End Schedule.

 
 
 
Section Handles.
  Context {St ptr T H : Type}.
  #[local] Abbreviation MD := (DslMonad.MD St ptr).
  Variable L : dsl_limits.
   
  Variable kill : Z -> option H -> Z -> MD T H unit.
  Implicit Types (d : dstate ptr T H).

  Definition get_handles : MD T H (list (handle H)) := pureD (fun d => (d_h d, d)).
  Definition handle_at (slot : N) : MD T H (handle H) := pureD (fun d => (nthN slot (d_h d) h_empty, d)).

   
  Definition dsl_hclear (slot : N) : MD T H unit :=
    e <- handle_at slot ;;
    if h_kind e =? 0 then ret tt
    else modify (fun d => sd_h d (set_nthN slot (d_h d) h_empty)) ;;; kill (h_kind e) (h_p e) (h_n e).

   
  Definition dsl_hput (kind : Z) (p : option H) (n : Z) : MD T H N :=
    slot <- dsl_choice (DSL_HANDLES L) ;;
    dsl_hclear slot ;;;
    modify (fun d => sd_h d (set_nthN slot (d_h d) {| h_kind := kind; h_p := p; h_n := n |})) ;;;
    ret slot.

   
  Definition dsl_hget (kind : Z) : MD T H (option (N * handle H)) :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    pureD (fun d => match hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d) with
                    | None => (None, d)
                    | Some slot => (Some (slot, nthN slot (d_h d) h_empty), d)
                    end).

   
  Definition dsl_hdrop (kind : Z) : MD T H bool :=
    start <- dsl_choice (DSL_HANDLES L) ;;
    d <- getD ;;
    match hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d) with
    | None => ret false
    | Some slot => dsl_hclear slot ;;; ret true
    end.

   
  Definition dsl_hset (kind : Z) (is_old : option H -> bool) (newp : option H) (n : Z) : MD T H bool :=
    pureD (fun d => match hset_scan (d_h d) kind is_old newp n with
                    | None => (false, d)
                    | Some hs => (true, sd_h d hs)
                    end).
End Handles.
