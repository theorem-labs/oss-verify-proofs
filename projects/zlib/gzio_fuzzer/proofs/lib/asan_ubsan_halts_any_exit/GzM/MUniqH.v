(* SPDX-License-Identifier: MIT *)
(** * GzM.MUniqH — (A1)'s uniqueness lemma at the patched harness: one call's result and end state are functions of
      the input and the file system

    The composition of the characterization rows (GzM/MUniqA's urows: the read and gzlib ones proved in GzM/MUniqR,
    the write ones, here section hypotheses) with gzopen's (GzM/MUniqO) and the harness's
    own steps (GzM/MHarness), at a node relation [ns] inside nstep_fo with a never-NULL allocator.
    - [op_abs] / [run_ops_abs]: one operation, and the call's (at most two) operations, on the control fields;
      NULL answers every call's error at once ([stop_null]); a handle's fields stay at LOOK with start 0 ([cj_op]),
      which pins gzseek's and gzrewind's rows;
    - [call_abs]: the call's result (0 where the temp file's name is an implied directory: mkstemp refused, the
      call returns at once, patch 05), [fs_end]: the file system it leaves (the temp file removed; nothing changed
      where its name is an implied directory);
    - [ok_op] / [ok_ops]: every Ok path of the operations ends with [run_ops_abs]'s stop flag, the file system
      moved only at the temp file's name ([fs_mv]), and on NULL not at all;
    - [ok_fuzz_one]: every Ok path of one patched call from [hinv] ends with [call_abs]'s result, lps's starting fd
      table and [fs_end]'s file system;
    - [gz_harness_unique]: MUniqP's [harness_unique] at this instance, from [hinv] on both sides.
    zlib 1.4: [cj] is [how <> COPY] (a 'G' read handle goes to GZIP at its first look); GRead's stop
    flag is gzread's -1 (1.4: also when nothing was read after a serious error); MUniqA's rows take and give
    [again] = 0, threaded from gzopen (MUniqO's [ok_gzopen]) through [ok_call] .. [ok_ops]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling Decode RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioNodes GzioNodesFO GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MOwn MHandle MDriver MApiS MSafeFO MHarnessP MHarness MOkP
  MUniqP MUniqA MUniqR MUniqO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MUniqH () := KReplay.lz_vm "#$'gI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3GzH:GzioDecode3gop00!s}e6GzInst4GzSt3GSt00C!tygM4MOkP5ospecI47Corelib4Init9Datatypes4prod00!sF<6option!u]g2Gz6GzDefs4gzs!u\h!vX/4gptr!u^=bool00I4ELinuxProcessSemantics?!s<25State5Model!v<45Logic2eq!wok9MHarnessP8run_op_p!t#e4Spec5Monad1M!w1q5gzops!szrhzopsK!zFC2!wR83and00K!{KA1!wsi6MUniqH9stop_null!t`,7Numbers7BinNums1Z!y8k!tC%O;ok_bind_retK!tE?3!sD=8positive03!y{p4mretC56Stdlib6ZArith6BinInt1Z3ltb!u$@1K!#7Ew1!#6Im9ospec_retC!zC78eq_!wb$K!za<1K!#3P:1!wRp5mbindC!#7Yf5GzOps5g!swr4gret!svh7GzWrite6gzputc!#=|tvla!#;g=4lis!#=Hj!tE/9vla_byte!#5j<!tI%1!ti=uni!til;Gzio!#:E%;h_vla_close!}my2K!uKA1!uKu:!uK%openK!t't8vla_init02!{[vs!z<t8upto_nul!#7w<eqb!xjy3!v@p8gzfwrite!#8Wm:!#8W$bind!yA~!v#g!#E404vsz!#<Vy4C:!tzg!#B;%4Harn7ok_cell!x}h6GzRead6gzread!uzy5!#;fjLib6gzseekK!#L>@2!u?y6!s}y7!x8rgetc!txy8!txo8gzun!tz}9!vtus!sykDefs>Z_STREAM_ERROR!u{y:!#9&o;gzsetparams!t~y;!t~p7gzflush!tzy<!#<~rprintf!#CHt5FMT_D!#GUA2I!#7KiOps6gz_arg00K!szu!#=>y=!w=zF!uyv2!tzu:f32_to_f64!v~y>!v~zC!t}y?!t}zS!x}v3!uyy@C!s}s:no_percent!u%yA!#E?m8gzoffse!tyzB!tyqrew!#N3k!ty3!|qzD!#Dzqdirec!wtzE!wtqbuffer!tyyF!s}yG!uxn:gzclearerr!#3jg!#Tx,9vsz_f!#R%|H!zso7gz!ty~I!s}yJ!#FtjClose7gz!#d\}K!s}yL!s}yM!s}yN".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* One call on the control fields                                            *)
(* ------------------------------------------------------------------------- *)

(** The harness's handles never reach COPY and keep start 0: the exactness gzseek's and gzrewind's rows take.
    1.4: a 'G' read handle goes to GZIP at its first look, so [how] is LOOK or GZIP (1.3.1: LOOK). *)
Definition cj (a : ctl) : Prop := c_how a <> COPY /\ c_start a = 0.
Definition ocj (fa : option ctl) : Prop := match fa with Some a => cj a | None => True end.

(** gzgets' exactness: nothing in [out]. *)
Definition gx (o : gop) (a : ctl) : Prop := match o with GGets _ => c_have a = 0 | _ => True end.
Definition ogx (o : gop) (fa : option ctl) : Prop := match fa with Some a => gx o a | None => True end.

(** An operation's stop flag on NULL: every gz call answers its error at once. *)
Definition stop_null (o : gop) : bool :=
  match o with
  | GPutc _ | GPuts _ | GFwrite _ _ _ | GRead _ | GSeek _ _ | GUngetc _ | GSetparams _ _ | GBuffer _ => true
  | _ => false
  end.

Section Abs.
Variable dvalid : Z -> Z -> bool.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

(** One operation on a handle: its control fields afterwards (NULL after GClose) and the stop flag. *)
Definition op_abs_some (o : gop) (a : ctl) : option ctl * bool :=
  match o with
  | GPutc c => (Some (fst (u_putc dvalid a c)), snd (u_putc dvalid a c) <? 0)
  | GPuts v =>
      let s := upto_nul (vla_bytes v []) in (Some (fst (u_puts dvalid a s)), snd (u_puts dvalid a s) <? 0)
  | GFwrite sz n _ => (Some (fst (u_fwrite dvalid a sz n)), snd (u_fwrite dvalid a sz n) =? 0)
  | GRead sz => (Some (fst (u_read a sz)), snd (u_read a sz) <? 0)   (* 1.4: -1 also after a serious error *)
  | GSeek off w => (Some (fst (u_seek a off w)), snd (u_seek a off w) <? 0)
  | GGetc | GGetc_ => (Some (u_getc a), false)
  | GUngetc c => (Some (fst (u_ungetc a c)), snd (u_ungetc a c) <? 0)
  | GGets sz => (Some (u_gets a sz), false)
  | GSetparams l st => (Some (fst (u_setparams dvalid a l st)), snd (u_setparams dvalid a l st) <? 0)
  | GFlush fl => (Some (fst (u_flush dvalid a fl)), false)
  | GPrintfD v => (Some (fst (u_printf dvalid vsnprintf a FMT_D [GaInt v])), false)
  | GPrintfF b => (Some (fst (u_printf dvalid vsnprintf a FMT_F [GaDouble (f32_to_f64 b)])), false)
  | GPrintfC c => (Some (fst (u_printf dvalid vsnprintf a FMT_C [GaInt c])), false)
  | GPrintfS v => (Some (fst (u_printf dvalid vsnprintf a FMT_S [GaStr (upto_nul (vla_bytes v []))])), false)
  | GPrintfFmt v => (Some (fst (u_printf dvalid vsnprintf a (upto_nul (no_percent (vla_bytes v []))) [])), false)
  | GRewind => (Some (fst (u_rewind_st a)), false)
  | GDirect => (Some (u_direct a), false)
  | GBuffer sz => (Some (fst (u_buffer a sz)), snd (u_buffer a sz) <? 0)
  | GClearerr => (Some (u_clearerr a), false)
  | GFread sz n => (Some (u_fread a sz n), false)
  | GClose => (None, false)
  | GTell | GOffset | GEof | GError | GVersion | GCompileFlags | GCrcTable | GZError _ => (Some a, false)
  end.

Definition op_abs (o : gop) (fa : option ctl) : option ctl * bool :=
  match fa with None => (None, stop_null o) | Some a => op_abs_some o a end.

(** The operations as [run_ops_p] runs them: the second only if the first did not stop the call. *)
Fixpoint run_ops_abs (fa : option ctl) (os : list gop) : bool :=
  match os with
  | [] => false
  | o :: os' => if snd (op_abs o fa) then true else run_ops_abs (fst (op_abs o fa)) os'
  end.

(** One patched call's result, from the input and the file system it starts on.  Where the temp file's name is an
    implied directory, mkstemp is refused and the call (patch 05) runs no operation and returns 0. *)
Definition call_abs (d : list Z) (FS : Fs.Fs) : Z :=
  let pl := dec_plan d in
  if run_ops_abs (gzopen_abs (fs_under FS GZP) (upto_nul (vla_bytes (p_mode pl) [])))
       (if fs_under FS GZP then [] else p_ops pl) then -1 else 0.

(** Each abstract function keeps a handle at LOOK with start 0: the setters other than [cs_how] by conversion, the
    rest one definition at a time, each [let] of an earlier function's result through that function's lemma. *)
Lemma cj_err : forall v a, cj a -> cj (cs_err v a). Proof. intros v a H. exact H. Qed.
Lemma cj_size : forall v a, cj a -> cj (cs_size v a). Proof. intros v a H. exact H. Qed.
Lemma cj_want : forall v a, cj a -> cj (cs_want v a). Proof. intros v a H. exact H. Qed.
Lemma cj_pos : forall v a, cj a -> cj (cs_pos v a). Proof. intros v a H. exact H. Qed.
Lemma cj_have : forall v a, cj a -> cj (cs_have v a). Proof. intros v a H. exact H. Qed.
Lemma cj_seek : forall v a, cj a -> cj (cs_seek v a). Proof. intros v a H. exact H. Qed.
Lemma cj_skip : forall v a, cj a -> cj (cs_skip v a). Proof. intros v a H. exact H. Qed.
Lemma cj_eof : forall v a, cj a -> cj (cs_eof v a). Proof. intros v a H. exact H. Qed.
Lemma cj_past : forall v a, cj a -> cj (cs_past v a). Proof. intros v a H. exact H. Qed.
Lemma cj_level : forall v a, cj a -> cj (cs_level v a). Proof. intros v a H. exact H. Qed.
Lemma cj_strategy : forall v a, cj a -> cj (cs_strategy v a). Proof. intros v a H. exact H. Qed.
Lemma cj_direct : forall v a, cj a -> cj (cs_direct v a). Proof. intros v a H. exact H. Qed.
Lemma cj_junk : forall v a, cj a -> cj (cs_junk v a). Proof. intros v a H. exact H. Qed.
Lemma cj_skip14 : forall v a, cj a -> cj (cs_skip14 v a). Proof. intros v a H. exact H. Qed.

(** 1.4: [how] goes to LOOK (gz_reset) or GZIP (a 'G' handle's look), never to COPY. *)
Lemma cj_how_look : forall a, cj a -> cj (cs_how LOOK a).
Proof. intros a H. split; [cbn [c_how cs_how]; unfold LOOK, COPY; lia| exact (proj2 H)]. Qed.
Lemma cj_how_gzip : forall a, cj a -> cj (cs_how GZIP a).
Proof. intros a H. split; [cbn [c_how cs_how]; unfold GZIP, COPY; lia| exact (proj2 H)]. Qed.

Lemma cj_error : forall e a, cj a -> cj (u_error e a). Proof. intros e a H. exact H. Qed.

Lemma cj_reset : forall a, cj a -> cj (u_reset a).
Proof.
  intros a H. unfold u_reset. cbv zeta. apply cj_pos. apply cj_error. apply cj_skip14.
  destruct (c_mode (cs_past 0 (cs_have 0 a)) =? GZ_READ); [apply cj_junk, cj_how_look; exact H| exact H].
Qed.

Create HintDb cjdb.
Local Hint Resolve cj_err cj_size cj_want cj_pos cj_have cj_seek cj_skip cj_eof cj_past cj_level cj_strategy
  cj_direct cj_junk cj_skip14 cj_how_look cj_how_gzip cj_error cj_reset : cjdb.

(** A [let] of a function's result: its first component keeps [cj] by that function's lemma. *)
Local Ltac cj_pair :=
  match goal with
  | |- context [match ?p with (_, _) => _ end] =>
      lazymatch p with
      | (_, _) => fail
      | _ _ =>
          let x := fresh "x" in let y := fresh "y" in let E := fresh "E" in
          destruct p as [x y] eqn:E;
          try (assert (cj x) by (change (cj (fst (x, y))); rewrite <- E; eauto with cjdb))
      | _ => fail
      end
  end.

Local Ltac cjt :=
  repeat (cbv beta iota zeta; cbn [fst snd];
          first [ match goal with |- context [if ?b then _ else _] => destruct b end | cj_pair ]);
  cbv beta iota zeta; cbn [fst snd]; eauto with cjdb.

Lemma cj_init : forall a, cj a -> cj (fst (u_init dvalid a)). Proof. intros a H. unfold u_init. cjt. Qed.
Local Hint Resolve cj_init : cjdb.
Lemma cj_init0 : forall a, cj a -> cj (fst (u_init0 dvalid a)). Proof. intros a H. unfold u_init0. cjt. Qed.
Local Hint Resolve cj_init0 : cjdb.
Lemma cj_comp : forall a, cj a -> cj (fst (u_comp dvalid a)). Proof. intros a H. unfold u_comp. cjt. Qed.
Local Hint Resolve cj_comp : cjdb.
Lemma cj_zero : forall a, cj a -> cj (fst (u_zero dvalid a)). Proof. intros a H. unfold u_zero. cjt. Qed.
Local Hint Resolve cj_zero : cjdb.
Lemma cj_seekp : forall a, cj a -> cj (fst (u_seekp dvalid a)). Proof. intros a H. unfold u_seekp. cjt. Qed.
Local Hint Resolve cj_seekp : cjdb.
Lemma cj_write : forall a len, cj a -> cj (fst (u_write dvalid a len)).
Proof. intros a len H. unfold u_write. cjt. Qed.
Local Hint Resolve cj_write : cjdb.
Lemma cj_putc : forall a c, cj a -> cj (fst (u_putc dvalid a c)). Proof. intros a c H. unfold u_putc. cjt. Qed.
Lemma cj_puts : forall a s, cj a -> cj (fst (u_puts dvalid a s)). Proof. intros a s H. unfold u_puts. cjt. Qed.
Lemma cj_fwrite : forall a sz n, cj a -> cj (fst (u_fwrite dvalid a sz n)).
Proof. intros a sz n H. unfold u_fwrite. cjt. Qed.
Lemma cj_flush : forall a fl, cj a -> cj (fst (u_flush dvalid a fl)).
Proof. intros a fl H. unfold u_flush. cjt. Qed.
Lemma cj_setparams : forall a l st, cj a -> cj (fst (u_setparams dvalid a l st)).
Proof. intros a l st H. unfold u_setparams. cjt. Qed.
Lemma cj_printf : forall a fmt args, cj a -> cj (fst (u_printf dvalid vsnprintf a fmt args)).
Proof. intros a fmt args H. unfold u_printf. cjt. Qed.
Lemma cj_avail : forall a, cj a -> cj (fst (u_avail a)). Proof. intros a H. unfold u_avail. cjt. Qed.
Local Hint Resolve cj_avail : cjdb.
Lemma cj_look : forall a, cj a -> cj (fst (u_look a)). Proof. intros a H. unfold u_look. cjt. Qed.
Local Hint Resolve cj_look : cjdb.
Lemma cj_decomp : forall a, cj a -> cj (fst (u_decomp a)). Proof. intros a H. unfold u_decomp. cjt. Qed.
Local Hint Resolve cj_decomp : cjdb.
Lemma cj_fetch : forall a, cj a -> cj (fst (u_fetch a)). Proof. intros a H. unfold u_fetch. cjt. Qed.
Local Hint Resolve cj_fetch : cjdb.
Lemma cj_skip_have : forall a, cj a -> cj (u_skip_have a). Proof. intros a H. unfold u_skip_have. cjt. Qed.
Local Hint Resolve cj_skip_have : cjdb.
Lemma cj_eofchk : forall a, cj a -> cj (u_eofchk a). Proof. intros a H. unfold u_eofchk. cjt. Qed.
Local Hint Resolve cj_eofchk : cjdb.
Lemma cj_skip_eof : forall a, cj a -> cj (u_skip_eof a). Proof. intros a H. unfold u_skip_eof. cjt. Qed.
Local Hint Resolve cj_skip_eof : cjdb.
Lemma cj_skip_end : forall a, cj a -> cj (fst (u_skip_end a)). Proof. intros a H. unfold u_skip_end. cjt. Qed.
Local Hint Resolve cj_skip_end : cjdb.
Lemma cj_skip' : forall a, cj a -> cj (fst (u_skip a)). Proof. intros a H. unfold u_skip. cjt. Qed.
Local Hint Resolve cj_skip' : cjdb.
Lemma cj_skipp : forall a, cj a -> cj (fst (u_skipp a)). Proof. intros a H. unfold u_skipp. cjt. Qed.
Local Hint Resolve cj_skipp : cjdb.
Lemma cj_rfill : forall a len, cj a -> cj (fst (u_rfill a len)). Proof. intros a len H. unfold u_rfill. cjt. Qed.
Local Hint Resolve cj_rfill : cjdb.
Lemma cj_rend : forall a len, cj a -> cj (u_rend a len). Proof. intros a len H. unfold u_rend. cjt. Qed.
Local Hint Resolve cj_rend : cjdb.
Lemma cj_rloop : forall a len, cj a -> cj (fst (u_rloop a len)). Proof. intros a len H. unfold u_rloop. cjt. Qed.
Local Hint Resolve cj_rloop : cjdb.
Lemma cj_gz_read : forall a len, cj a -> cj (fst (u_gz_read a len)).
Proof. intros a len H. unfold u_gz_read. cjt. Qed.
Local Hint Resolve cj_gz_read : cjdb.
Lemma cj_read : forall a len, cj a -> cj (fst (u_read a len)). Proof. intros a len H. unfold u_read. cjt. Qed.
Lemma cj_fread : forall a sz n, cj a -> cj (u_fread a sz n). Proof. intros a sz n H. unfold u_fread. cjt. Qed.
Lemma cj_getc : forall a, cj a -> cj (u_getc a). Proof. intros a H. unfold u_getc. cjt. Qed.
Lemma cj_ungetc : forall a c, cj a -> cj (fst (u_ungetc a c)). Proof. intros a c H. unfold u_ungetc. cjt. Qed.
Lemma cj_gets : forall a len, cj a -> cj (u_gets a len). Proof. intros a len H. unfold u_gets. cjt. Qed.
Lemma cj_direct' : forall a, cj a -> cj (u_direct a). Proof. intros a H. unfold u_direct. cjt. Qed.
Lemma cj_buffer : forall a sz, cj a -> cj (fst (u_buffer a sz)). Proof. intros a sz H. unfold u_buffer. cjt. Qed.
Lemma cj_rewind_st : forall a, cj a -> cj (fst (u_rewind_st a)). Proof. intros a H. unfold u_rewind_st. cjt. Qed.
Local Hint Resolve cj_rewind_st : cjdb.
Lemma cj_clearerr : forall a, cj a -> cj (u_clearerr a). Proof. intros a H. unfold u_clearerr. cjt. Qed.
Lemma cj_useek : forall a off w, cj a -> cj (fst (u_seek a off w)). Proof. intros a off w H. unfold u_seek. cjt. Qed.
Local Hint Resolve cj_putc cj_puts cj_fwrite cj_flush cj_setparams cj_printf cj_read cj_fread cj_getc cj_ungetc
  cj_gets cj_direct' cj_buffer cj_clearerr cj_useek : cjdb.

(** Every operation keeps a handle away from COPY with start 0. *)
Lemma cj_op : forall o a, cj a -> ocj (fst (op_abs_some o a)).
Proof. intros o a H. destruct o; cbn [op_abs_some fst ocj]; first [exact I | eauto with cjdb]. Qed.

Lemma ocj_op : forall o fa, ocj fa -> ocj (fst (op_abs o fa)).
Proof. intros o [a|] H; [exact (cj_op o a H)| exact I]. Qed.

End Abs.

(** The file system a call leaves: the temp file removed, or nothing changed where its name is an implied
    directory. *)
Definition fs_end (FS : Fs.Fs) : Fs.Fs := if fs_under FS GZP then FS else fs_remove (fs_set FS GZP []) GZP.

(** gzopen's fresh handle is at LOOK with start 0 and nothing in [out]. *)
Lemma gzopen_abs_fresh : forall u m a, gzopen_abs u m = Some a -> cj a /\ c_have a = 0.
Proof.
  intros u m a. unfold gzopen_abs. destruct u; [discriminate|].
  destruct (parse_mode m mode0) as [pm|]; [|discriminate].
  destruct (pm_mode pm =? GZ_NONE); [discriminate|].
  destruct ((pm_mode pm =? GZ_READ) && (pm_direct pm =? 1)); [discriminate|].
  destruct (negb (pm_mode pm =? GZ_READ) && (pm_direct pm =? -1)); [discriminate|].
  destruct (negb (pm_mode pm =? GZ_READ) && pm_excl pm); [discriminate|].
  intros E. injection E as <-. split; [split; [cbn [c_how a_fresh]; unfold LOOK, COPY; lia| reflexivity]| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The file system's moves at the temp file's name                           *)
(* ------------------------------------------------------------------------- *)

(** The file system moved only at the temp file's name. *)
Definition fs_mv (F F' : Fs.Fs) : Prop := F' = F \/ exists d, F' = fs_set F GZP d.

Lemma fs_mv_refl : forall F, fs_mv F F.
Proof. intros F. left. reflexivity. Qed.

Lemma fs_mv_trans : forall F1 F2 F3, fs_mv F1 F2 -> fs_mv F2 F3 -> fs_mv F1 F3.
Proof.
  intros F1 F2 F3 [->|(d1 & ->)] [->|(d2 & ->)].
  - left. reflexivity.
  - right. exists d2. reflexivity.
  - right. exists d1. reflexivity.
  - right. exists d2. apply ms_fs_set_set.
Qed.

Lemma fs_mv_set : forall F d F', fs_mv (fs_set F GZP d) F' -> exists d', F' = fs_set F GZP d'.
Proof. intros F d F' [->|(d' & ->)]; [exists d; reflexivity| exists d'; apply ms_fs_set_set]. Qed.

(** Removing a name just set forgets what it was set to. *)
Lemma fs_remove_set_any : forall fs p d d', fs_remove (fs_set fs p d) p = fs_remove (fs_set fs p d') p.
Proof.
  induction fs as [|[q e] r IH]; intros p d d'; cbn [fs_set].
  - cbn [fs_remove]. rewrite path_eqb_refl. reflexivity.
  - destruct (path_ltb p q).
    + cbn [fs_remove]. rewrite path_eqb_refl. reflexivity.
    + destruct (path_eqb p q) eqn:E.
      * cbn [fs_remove]. rewrite path_eqb_refl. reflexivity.
      * cbn [fs_remove]. rewrite E. rewrite (IH p d d'). reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The harness's steps on Ok paths                                           *)
(* ------------------------------------------------------------------------- *)

Section Harn.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable ns : node -> Model -> resp -> Model -> list event -> Prop.
Variable dvalid : Z -> Z -> bool.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation hops := (hzops out).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).

(** MHarness's premises. *)
Hypothesis ROWS : api_rows dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                    d_end i_init2 i_inflate i_reset i_end gfuel.
Local Notation R f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                         d_end i_init2 i_inflate i_reset i_end gfuel ROWS).
Hypothesis PF80 : pf80 vsnprintf.
Variables OB WMAX : Z.
Hypothesis OB0 : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= OB.
Hypothesis WC : forall k, 0 <= k <= KMAX -> wcost k <= WMAX.
Hypothesis WMAX_nn : 0 <= WMAX.
Hypothesis CAP : OB + 3 * WMAX < WFILE_MAX.
Local Notation hci := (hci dblocks iblocks dsinv obound OB WMAX).

(** The node relation, the allocator, inflateInit2. *)
Hypothesis NS_FO : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep_fo n mo rsp mo' evs.
Hypothesis U_MALLOC : u_malloc ns.
Hypothesis U_IINIT : u_iinit i_init2 ns.

(** The write side's rows. *)
Local Notation UW f := (f dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                          d_end i_init2 i_inflate i_reset i_end gfuel ns dvalid).
Hypothesis UW_PUTC : UW uw_putc.
Hypothesis UW_PUTS : UW uw_puts.
Hypothesis UW_FWRITE : UW uw_fwrite.
Hypothesis UW_FLUSH : UW uw_flush.
Hypothesis UW_SETPARAMS : UW uw_setparams.
Hypothesis UW_PRINTF : UW uw_printf.

(** The read and gzlib rows (GzM/MUniqR). *)
Local Notation UR f := (f strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                          i_end gfuel ns U_MALLOC U_IINIT dblocks iblocks dsinv obound wcost).
Local Notation ULM f := (f strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                           i_end ns U_MALLOC dblocks iblocks dsinv obound wcost).
Local Notation UL0 f := (f strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                           i_end ns dblocks iblocks dsinv obound wcost).

Local Ltac gzr := cbn [gbind gret gunr gzops] in *.

Lemma ns_sub_h : forall n mo rsp mo' evs, ns n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs H. exact (nstep_fo_sub _ _ _ _ _ (NS_FO _ _ _ _ _ H)). Qed.

(** A characterization of a call that maps its result. *)
Lemma ospec_of_map : forall {A B} (m : Monad.M GSt A) (h : A -> B) (P : GSt -> Model -> Prop) Q,
  ospec ns P (mbind m (fun a => mret (h a))) Q -> ospec ns P m (fun a s mo => Q (h a) s mo).
Proof.
  intros A B m h P Q H s mo tr a s' mo' HP Hp. apply (H s mo tr (h a) s' mo' HP).
  unfold mbind. apply tpath_ebind. right. exists tr, (a, s'), mo', []. split; [exact Hp|].
  split; [cbn; repeat split; reflexivity| symmetry; apply app_nil_r].
Qed.

(** The harness's cells and their close. *)
Lemma ok_cell : forall (P : GSt -> Model -> Prop) i, ospec ns P (h_vla_open hops i) (fun _ => P).
Proof.
  intros P i. change (h_vla_open hops i) with (g_vla_open i). unfold g_vla_open.
  destruct i as [v|v|sz].
  - eapply ospec_bind with (Q1 := fun _ => P); [apply ospec_pick; intros s mo bs H; exact H|].
    intros J. apply ospec_ret. intros s mo H. exact H.
  - apply ospec_ret. intros s mo H. exact H.
  - eapply ospec_bind with (Q1 := fun _ => P); [apply ospec_pick; intros s mo bs H; exact H|].
    intros J. apply ospec_ret. intros s mo H. exact H.
Qed.

Lemma ok_cell_zero : forall (P : GSt -> Model -> Prop) v,
  ospec ns P (h_vla_open hops (VZero v)) (fun J s mo => P s mo /\ J = vla_bytes v []).
Proof.
  intros P v. change (h_vla_open hops (VZero v)) with (@mret GSt _ (vla_bytes v [])).
  apply ospec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

Lemma ok_vclose : forall (P : GSt -> Model -> Prop), ospec ns P (h_vla_close hops) (fun _ => P).
Proof. intros P. change (h_vla_close hops) with (@mret GSt unit tt). apply ospec_ret. intros s mo H. exact H. Qed.

(** What an API row needs, from [hci] (MHarness's [hci_api]). *)
Lemma hci_pre : forall Y i g s mo k, 0 <= k <= KMAX -> 0 <= i <= 1 -> hci Y i (Some g) s mo ->
  h_own Y (CAPV OB WMAX) (Some g) s mo /\ gz_room (Some g) k /\ gz_low1 (Some g) /\ fd_on s (g_fd g) GZP
  /\ w_cap obound wcost s (Some g) k (CAPV OB WMAX).
Proof.
  intros Y i g s mo k Hk Hi [Ho Hc]. destruct Hc as (Hfd & Hon & _ & _ & Hused & Hx & Hfl).
  assert (Hiw : i * WMAX <= WMAX) by nia.
  split; [exact Ho|]. split; [|split; [|split]].
  - intros g0 E. injection E as E'. subst g0. unfold gz_used in Hused. unfold POS_MAX, KMAX in *. lia.
  - intros g0 E. injection E as E'. subst g0. unfold POS_MAX. lia.
  - rewrite Hfd. exact Hon.
  - intros g0 E Hw. injection E as E'. subst g0. rewrite Hfd. specialize (Hfl Hw). pose proof (WC k Hk).
    unfold CAPV. lia.
Qed.

(** A call's D row on a handle: the file system moves only at the temp file's name. *)
Lemma ok_move : forall {A} k (hd : option G -> A -> option G) m Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd m -> 0 <= k <= KMAX -> 0 <= i <= 1 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g)) (fun _ s _ => fs_mv (gs_fs s0) (gs_fs s)).
Proof.
  intros A k hd m Y i g s0 Hrow Hk Hi. apply ospec_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  assert (Hon' : forall g0, Some g = Some g0 -> fd_on s (g_fd g0) GZP)
    by (intros g0 E; injection E as E'; subst g0; exact Hon).
  eapply ospec_pre.
  - eapply ospec_post; [apply (ospec_of_mspec ns); [exact ns_sub_h| exact (Hrow Y (CAPV OB WMAX) (Some g) GZP s Hr Hl Hon' Hw)]|].
    intros r s' mo' (_ & _ & _ & Hmove & _). exact (proj2 (Hmove g eq_refl)).
  - intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** A call's D row and its characterization row together, on a handle. *)
Lemma ok_call : forall {A} k (m : option G -> Monad.M GSt (option G * A)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd1 m -> urow dblocks iblocks dsinv obound wcost ns k m X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> g_again g = 0 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ exists g', fst r = Some g' /\ Rr (alpha g) (snd r) /\ (X (alpha g) -> alpha g' = U (alpha g))
                                /\ g_again g' = 0).
Proof.
  intros A k m X U Rr Y i g s0 Hrow Hu Hk Hi Hag. apply ospec_conj; [exact (ok_move k hd1 m Y i g s0 Hrow Hk Hi)|].
  apply ospec_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospec_pre; [exact (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Hag)|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** The same for gzread and gzfread, whose rows drop the bytes read. *)
Lemma ok_call2 : forall {B D} k (m : option G -> Monad.M GSt (option G * B * D)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost k hd2 m ->
  urow dblocks iblocks dsinv obound wcost ns k (fun f => drop3 (m f)) X U Rr ->
  0 <= k <= KMAX -> 0 <= i <= 1 -> g_again g = 0 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
       /\ exists g', fst (fst r) = Some g' /\ Rr (alpha g) (snd (fst r)) /\ (X (alpha g) -> alpha g' = U (alpha g))
                     /\ g_again g' = 0).
Proof.
  intros B D k m X U Rr Y i g s0 Hrow Hu Hk Hi Hag. apply ospec_conj; [exact (ok_move k hd2 m Y i g s0 Hrow Hk Hi)|].
  apply ospec_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo k Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospec_pre;
    [exact (ospec_of_map (m (Some g)) (fun p => (fst (fst p), snd (fst p))) _ _
              (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Hag))|].
  intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** The same for gzclearerr, which returns only the handle. *)
Lemma ok_calli : forall (m : option G -> Monad.M GSt (option G)) X U Rr Y i g s0,
  api_s dblocks iblocks dsinv obound wcost 0 hdi m ->
  urow dblocks iblocks dsinv obound wcost ns 0 (fun f => mbind (m f) (fun f' => mret (f', tt))) X U Rr ->
  0 <= i <= 1 -> g_again g = 0 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (m (Some g))
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ exists g', r = Some g' /\ (X (alpha g) -> alpha g' = U (alpha g)) /\ g_again g' = 0).
Proof.
  intros m X U Rr Y i g s0 Hrow Hu Hi Hag.
  assert (Hk : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  apply ospec_conj; [exact (ok_move 0 hdi m Y i g s0 Hrow Hk Hi)|].
  apply ospec_pointwise. intros s mo [<- Hc].
  destruct (hci_pre Y i g s mo 0 Hk Hi Hc) as (Ho & Hr & Hl & Hon & Hw).
  eapply ospec_pre;
    [eapply ospec_post;
       [exact (ospec_of_map (m (Some g)) (fun f' => (f', tt)) _ _ (Hu Y (CAPV OB WMAX) g GZP s Hr Hl Hon Hw Hag))|]|].
  - intros r s' mo' (g' & E & _ & HX & HG). exists g'. split; [exact E|]. split; [exact HX| exact HG].
  - intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** gzclose on a handle: the file system moves only at the temp file's name. *)
Lemma ok_close_mv : forall Y i g s0, 0 <= i <= 2 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (gzclose gops gfuel (Some g))
    (fun _ s _ => fs_mv (gs_fs s0) (gs_fs s)).
Proof.
  intros Y i g s0 Hi. apply ospec_pointwise. intros s mo [<- [Ho Hc]].
  destruct Hc as (Hfd & Hon & _ & _ & Hused & Hx & Hfl).
  assert (Hiw : i * WMAX <= 2 * WMAX) by nia.
  assert (Hr : gz_room (Some g) 0)
    by (intros g0 E; injection E as E'; subst g0; unfold gz_used in Hused; unfold POS_MAX, KMAX in *; lia).
  assert (Hon' : forall g0, Some g = Some g0 -> fd_on s (g_fd g0) GZP)
    by (intros g0 E; injection E as E'; subst g0; rewrite Hfd; exact Hon).
  assert (Hw : w_cap obound wcost s (Some g) 0 (CAPV OB WMAX)).
  { intros g0 E Hm. injection E as E'. subst g0. rewrite Hfd. specialize (Hfl Hm).
    pose proof (WC 0 ltac:(unfold KMAX; lia)). unfold CAPV. lia. }
  eapply ospec_pre.
  - eapply ospec_post; [apply (ospec_of_mspec ns); [exact ns_sub_h| exact (R r_close Y (CAPV OB WMAX) (Some g) GZP s Hr Hon' Hw)]|].
    intros r s' mo' (_ & Hsome & _). exact (proj2 (Hsome g eq_refl)).
  - intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(* ------------------------------------------------------------------------- *)
(* One operation                                                             *)
(* ------------------------------------------------------------------------- *)

Local Ltac nstep :=
  cbv beta iota zeta;
  first [ apply ok_bind_ret
        | eapply ospec_bind; [apply ok_cell|]; intros ?
        | eapply ospec_bind; [apply ok_vclose|]; intros ?
        | apply ospec_ret; intros ? ? ->; split; reflexivity ].

(** On NULL every operation answers its error at once and changes nothing. *)
Lemma ok_op_none : forall o s0, ospec ns (fun s _ => s = s0) (run_op_p gops hops gfuel None o)
  (fun r s _ => r = (None, stop_null o) /\ s = s0).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MUniqH ()) [] "#%k/p%1p%2p%3p%4p'2g0000S10g001GS11Q!s1$2[S12Q11p,2nsg003lS13g004LS14g004ng006AS15p,2DSp,2ISO3S16O1S17g007TS18O2S19Q11g0084S1:g008jS1;Q11f1f3O3S1<pB0000i201spB0120g009DS1=g00:]S1>Q11O1Q!t7/g00;lp,4CE__!s<,p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1?g00=@S1@p,3outO1p,5gfuelg00>TS1AQ!v2%Bf0O9Q!v+$Q!v#$?6S1CQ1;Q19f2g00?QS1DQ17Q18Q1Bg00@1S1Ef3O1O4O3Q!vS'4O3S1FO2!vU%!vP%i211r!s1$1O6f1g00AHS1Gg00AfS1H!x2$Q13!t'$GO2S1I!tW$!t<%G!t<%C?S1Jg00C]S1KO1O4S1LQ1I!s]+Q!wO$Q19O2S1Mf0g00DBS1N!s;%!ss'8!tL$ETS1O!sI$F1S1PO2O4S1QO3i222x0i231fn2001122000120123121i241x!u=$4S1R!vG%Q1F!u`/S1S!vb+Q!v],Q!vX-Q1Eg00FOS1T!v[$!uA$U!v`-5O3S1V!v`1!v[%S1Wg00GfS1X!{a'!uR/!t'$OQ1JQ1KO1Q!uO'YQ1SQ1W!t~+g00I;S1ZQ11f5!s<$!tv&Q1Y!tw2Q1Tf4!tr%!to+0f6O3S1[!to$!{u%IYS1\!sj-!uD,5!uD%]g00J4S1^!sH$UO2Q1^!sE$O2S1_O4f2f0O6i251H!s{$5i262mo!s2$6!t5%O7Q!~O,!sm$SQ!xL,YO3S1`Q1WO6eO8!sP4g00JNS1a!sU$!ys%N!s2'LO3S1bQ1RO5S1c!si%!sg7KaS1dQ!~M7Q1?!s|%g00M2S1e!sL@LO7S1f!zy1Mf0Q!s]?9Q1QO7!zR7!zM'gO9S1h!u4:Q!u/FNB!sI;!#37&Q1Bf0O8Q1gO9!t7<=!t7=!#403!yz$Tf0O1!sw'i271c!uI$7f0O1g00OVS1iQ!#3&%g00PmS1jQ1GO1!u,%Q!~I%RhS1k!s=$O2S1lQ!sJ+!xa/b!w;6a!#8L$SHS1m!sx%Sh!u9,!u%+O2S1nQ1mQ!#3W42Q1Of!||,oO3!}o%O5S1p!wy?qO5S!#5m%0S1sQ!#3AJUFS1t!#3A+uO3Q!#35:v!vX'!uy'LQ1q!t7$!s@-!un&V]S1w!s4$`!sq%S1x!sQ'!#3u0Y!s='!#3W%Q!#3RIt!#3R-!#3F'Q!#3A/!uD$]Q!#30%uO2Q!~~,!~y%!~sD`Q1v!~e9!x}'m!s5$nQ1xO5S1y!sV>r!srD!zK/W=S1z!yT6g00XZ!{N$3S1{Q1sO5!s~%!}`Q!t9+Q1{!s4,!~9BQ!#3r7!s[>!v;+m!#4ABoO7!{Q&9S1|!{Q01!{Q1}O9!ww&9!uo~!uo1g00Z7!#5&Eg00[KS1~!wf$8Q!tzH!#5<St!#5<&vO6ei281v!t2$8f0O1!w\$GQ!#5=+!ug0!#4z9!#:]'!#A[+Q1PO4S20O3S21!#5A9!xM1!#4z4g00\eS22!#5#+23!#5#+!#4|=24O5S!}S&0S26!~{'!#@b%8O3S27!#A`/28!tI$!#5EC]BS29f5f4f3O3O1O4S2:!#Ad,9O3!#5R72;!#5R120Q24Q28Q!s@/!v+%w!v+8Q1BQ22Q1P!v%+<O3S2=!#5t%2>!ss'!#5t/2<!s='!uP$27!#5t%9!#5t/2<!#5t229f6f5f4O!#Gw00f:!uW&!#6%/2<Q!u|-9f9O3!#62%2:!#B<'9O2!#69M28Q2=Q2;!#5E628!yU32>O5!sS=25!soD!~2026!st'!sV6!#5ht!#C#?20O7S2?!#63y23!#63+!#60=2@!#44,!v7~!v70g00^Y!#60Bf0f3f2Q1BO:Q!ttH!#6&R29f2f1f0O3!s{'!#6%$i296nitem!#T5$9i2:2sz!s2$:!sX'Q1Gg00_oS2A!tU,!v&-!#=39aES2Bg00bbf0O1O1S2CO3S2D!#6y23!vF$j!#E>&2EQ!#71'2E!~/$!sE+Q1LQ!#Eh&4S2FO3!sI$!sh/!yl&!yz-1Q1pi2;!#De';!#Q40<1l!yI3;12<!yI'GO5S2H!#4L&IQ1S!t8,!#6d$V!#7#0J!sR'KQ!#70Gd7S2L!#EO&!#EL<2Mg00eNS2NQ1SQ2CO2S2O!tY,!#6y%!v[%2FQ2GQ2J!tOFQ2L!#Dn&S2P!#8P,6O3S2Q!tY9R!#895xQ2JQ2R!#FT4!s=&!vJ&!#7^%6!#7^/!#FT42Lf5!#S$37O3S2S!#F`7!u1-6!u1%T!#7`&P!#7`'6O2S2U!#7cNJQ1`Q2R!#6r7JQ1y!sB:!y712Q!y71!yF&f0O1S2WQ2H!sl%i2=1a!sJ$=O;!#G?DQ2DQ2IO5Q2M!#D$]!}D/!sW=!}I&e!sG?2FO7!}CI|!}>0!#7H%!}9?XO9!#8'&!ud~!ud1g00fh!#7\BQ1Bf1O8Q!tpH!#7XSL!#F\%!sw$!#78%!#FW,!#Q93RQ2VQ!#3yGh;S2Yf4f3O2!~W%Z!~W-!|t$[!~W9\!~=6VQ2\!{P+!~=&7!~=CYf5f4!tL%!~?-8O3S2]!~?9!tq,7!tq%^!~?'Z!~?+7O2S2!#R7N2V!~?$\!~?8VQ1c!sB%!s@6h!s@<!#>MDiR!sI=Bf1!#[U+!t1;!yaTY!s|$2!sy'i2>6whenc!ym%>i2?6offset!s6$?!sT%Q!#d>;g00jdS2`O4S2a!z-'!yU&2O3S2b!#5H0c!zUIkDS2d!zO%eO3Q1<!zC9f!z+'b!z+&3!z+02aQ2eO3S2g!yn+4O3S2h!yn/!sC+3f3O3S2i!yc'e!yc+3O2S2j!ycOc!#L\+2aO3S2kQ2f!x06c!#FLBaO7S2l!sc$S2meQ2m!sj7!xtTdO9!t_'!#3C3!#He3!#lQ4Q!x_%nO3i2@1z!#Qm5@!v8$4S2oQ!xbKl[S2p!xb%q!xb>r!#Ov2aQ2cQ2r!xyEqO3S2sQ!xm2sQ!xa,qO2Q!xWS2kQ2r!#3<7c!#dL22oO5S2t!sV%!sT6!#\XW!yVAn!#iL7!wd+uO9S2v!t_[g00n2!#;`EO7Q!t8%w!t8<!{$TpO9!ss'!#;H8!#flJoES2x!#fl'2y!#HF=z!#f#72z!t4'!#f#J2x!#f#D!tW%!#f#&2y!#f#X2z!#e3:c!sB%!s@6h!s@<!x}D10\!x}Cf0Q1B!#:t'z!#AWix!#AW&z!#AW&7!#AW&!#Q`8!#Q277Q14!#Q5'1S2{O2S2|!tc$!#Q:$|!x8&2{!x8$A!sS,O4S2}O3!sI$3!sI'!#aLK!#6N%~!#oA,30i2A2o0!}t6A!}t&31O5S3!zh&S33!zK$!#PyH121S34!#PyD35Q!#Pi6!v2$2}Q31!#PiI34!#Pi'36O3Q!#P]937!#ap72k!uZ'8Q2JQ37!#8Q5!s=%!#Pi>2a!td6!#Pi+!#P]62aQ!t}%!#PQ&36O2Q!#PGR2kQ37!#PG:!y5138O5S39!sV;WQ32!sB%!t<$!#P+K33O5Q35!#MF~!#MF$!|;%!#P+=|Q2}O7!|56!#a2g~!#p?,3:!#a55!|I+;!#Ne,!v7~!v70g013H!#;uEf1O8Q!tpH!#5~R34!#5~%!sw$!v&$!#PW=D!#?N&Bg014[S3<O4S3=!#PmM166S3>!#Pm,3?O3Q!#Pa93@Q!$0E?3<!#m>&3AQ2VQ3@!tO&!#Pz93A!~N4>!#Pz/!#Pn63AQ!tr%!#Pb&3?O2Q!#PXS!#81&3AO3Q3@!#Pc:!#sw63=O3S3BQ1RO5!sa%!s_6!#DXC!#kH?3=O7S3C!#<r$!t1Zg017M!{3H!$:V$!t9?!{,T>!#Q{'!sy$i2B8strategy!w[$Bi2C5level!s5$C!#Q|&!{I33=Q2o!#DXJ18fS3D!#DX'3E!#;}=F!#:@41SQ3F!t4'!#DX8!#:@5D!#DXA2aQ!tW%!#DX&3E!#DXU2kQ3F!$&e@!vN%B!#L2$3G!sV%!#DRTQ3C!#J&$3H!si[g01:=!z8G0O8!t:$!t7<!z6TD!#6=&F!z4$D5flush!vv$D!#6F'!yx^;RS3I!yx,J!yx>K!yx9K!yxTI!yxFJ!yx0J!yxZK!yx:3G!sB%!s@6H!s@;!y;F<iS3L!y>Fg01>?g01?WS3Mg01@7S3Ng01AK!xA%kQ3NO1O3S3OO9!yg&K!ygjI!yg'K!yg$E5valu!#=/$E!yggB_S3P!yg,Q!yg>R!yg9R!ygTP!ygFQ!yg0Q!ygZR!yg>R!yg<R!#4gY!ybJD6Q3MQ!yX$ENg01F!#{:%!y_,!y\+R!y\jP!y\'!#sC$F4bit!#}[$F!y[gH?S3S!y[,T!y[>U!y[9U!y[TS!y[FT!y[0T!y[ZU!y[>U!y[<U!y[~g01IVQ!#3t,U!y>jS!y>'U!#Xt1!$:xN3B!s/$!#bc/30!#bC=3VO5S3W!wL%S3X!z6LJnS3Y!z6,Z!z6>[!{G53V!wr$[!#VP438!s@'!zj7[!zjTY!zjFZ!zj0Z!zjZ[!zj;9!sB>W!sB=!$8963XO5S3\!s[%!{IQ!sn0!#RtE!#D@'!yg5!#Tk6!yg+]!$5++S3^!tx~!tx3!}tJLE!#8Q'M]Q!$F8%!#8O0!u:/!u7<!~?TY!~?'[!$7<'!~?A!}DNO1S3_!}D,`!}D>a!}D<a!}D<a!}D9a!}DT_!}DF`!}D0`!}DZa!}D>a!}D>!sB<\!sB%!s@6^!s@;!{K~!{K?Q1~g01PH!{@2!{>3a!{>j_!{>'a!{>2!yc'G!t%$!$e-&G!#gX,b!#yvJ1QdS3c!{C%dO!#yv;3e!#yv73e!t0&!#yv<3dO3S3f!#yv13f!#yv+3d!#yvX3e!#yv@!v<%N!s2'!vE%O3Q3bO5!sc%!sa6!y>>!sv%e!sG@!t3&7!wT$l!wT'gO9!t?[g01S;!sI=BO6Q!t,@!z3Tc!ss,!#yU2!$$dL1TOS3h!yl%i!yl>j!yl9j!ylEiO3S3k!yl3k!yl-i!ylZj!yl:2t!sB%!s@6v!s@;!#T^EUf!xLA!#G2$j!xLjh!ss,!w?6!xIHW:S3l!xI%m!xI>n!x2EmO3S3o!x23o!x2-m!x2Zn!wn9l!s@$S3peQ3p!vnhlO9!t<'!|<020!|<OXQS3q!vq%r!vq>s!|<9s!w0ErO3S3t!w03t!w0-r!w0Zs!#7&@!v'%1Q2oO5!sS%!|3UQ2?!{l&s!|s[Y!$E`F!$0~%!t5<!y3Tq!ss,!$0{_1[=S3u!#E[+v!#E[=w!$0{73w!t4'!$0{J3u!$0{D!tW%!#E#'v!$0{X3w!#Ne:c!sB%!s@6h!s@<!xzE\T!#6o=f!tt$gO9!t/<!xtTu!#CL&w!#ys1!#7#Z]hS3x!xx%y!#34=z!~uEyO3S3{!~u3{!~u-y!~uZz!#7#;zO6S3|eQ3|!|rhxO9!t<'!|o'7!ve$B!s/$!$3;30!$3;$3}O3!u8$3S3~!w@L_?S40!w@$41!w@=42!xJ842!wWD41O3S43!wW243!wW,41!wWY42!#7N@!vR%N!s2'BO3Q3~O5!s^%!#6qP!sq%e!sG@BO7!s-$!$-V?3}O7!wj&44O9!tZ[g01`V!#BB@!t,@!zQS40!ss,GQ!$<9;!$fs7Q2Bg01al!#~#%1S45O3S46!#bq1!$f`?20!$f`,47!$f`I!#cR'!$f[-@!$\C=48O5S4!$0{%S4:Q2V!t-,!{N%[!|'/S4;!s5%!|yIcFS4<!$/i+!$/f<4=Q2NQ2VQ45O2!tP,!~k&!vH%47Q48Q4;!tIFQ4<!$/T+S4>O3Q27!tG9?!#Zt74;Q4?!~_5!s=&!v7&!~_&8!~_3!tZ56f5!$[+39!$vy7aQ!t|$!sK%8f8O!$vy&4>!$TA'8!$vyO4;Q2kQ4?!#3A64;Q39!sB:!zH+8!vU%f0O1Q4!sT&!t:$!$<q4!$26+!|1,46Q4:O5Q4=!}P6V!#[KI!|K/!sW=!$ewF47!$ewI!#fE'!$ew-!|Z@@!$:T,!ud~!ud0g01d]!sI;!#5#&f2f1Q1BO9Q!trH!#6&S<!$4A'!sy$!v-$!#_0$:!$4+&!#W+]f1S4A!~#%B!#=F=C!#=F8C!#=FDBO3S4D!#=F2D!#=F,B!#=FYC!#W+<!sB$!s@6v!s@<w!s@;!wwUAO9!ss'!#ic21!#o522k!#uv2A!#o5+4E!x5LgHS4F!x5%G!x5>H!x59H!x5EGO3S4I!x53I!x5-G!x5ZH!#R}E3BQ4EO5!sS%!#@nP!#sP;2l!wA?JO9!t<[g01h_!#3<B!#Cg$!t5@!z7TF!ss,!#MOZj4S4!%Sj$4L!y^>M!yGELO3S4N!yG3N!yG-L!yGZM!}x9l!s@$S4OeQ4O!vnhKO9!t<'!vn[kKS4P!vn%Q!vn>R!vnEQO3S4S!vn3S!vn-Q!vnZR!vn<RO6S4TeQ4T!vnhPO9!t<'!vn[lbS4U!vn%V!vn>W!vnEVO3S4X!vn3X!vn-V!vnZW!vn<WO6S4YeQ4Y!vnhUO9!t<'G!#{k7!vqHn9S4Z!#^x'4[!#^x<4!$|r&!#|bK4Z!#|bD!t@%!#^a&4[!#|bX4!$ze51S!w<$\O6S4]eQ4]!sG6!w<U!%O5$9!t@%i2G3er!%Ty$Gf0O1i2H1gn0112H010N11127111283112:1291281112:2112?12>0101!sL+!s<$C12B1112D1112E1112F!sm,!s'$01!s$%!sY$01!#GS$:129!s?'!sA%Gi2I2s!x+%Ii2J1!%_=$Jo").
Qed.

(** After a call on a handle: its result pair, the file system's move, the two rows' facts, [again] 0. *)
Local Ltac after1 :=
  let f' := fresh "f'" in let r := fresh "r" in
  intros [f' r]; apply ospec_pointwise; intros ? ? (Hmv & g' & Ef & HR & HX & HG); cbn [fst snd] in Ef, HR, HX;
  subst f'; cbv beta iota.

(** The handle a call returns is at [again] 0. *)
Local Ltac fin_ag HG := let g0 := fresh "g0" in let E0 := fresh "E0" in
  intros g0 E0; cbn [fst] in E0; injection E0 as <-; exact HG.

(** The post, from a row whose result and handle are both pinned. *)
Local Ltac fin_eq HR HX HG :=
  split; [assumption|]; split; [fin_ag HG|]; split; intros Hcj; [| intros _]; cbn [fst snd option_map op_abs_some];
  [ try rewrite HR; reflexivity | rewrite (HX I); reflexivity ].

(** The post, from a row that pins the handle only, of an operation that never stops the call. *)
Local Ltac fin_x HX HG :=
  split; [assumption|]; split; [fin_ag HG|];
  split; intros Hcj; [reflexivity| intros _; cbn [fst option_map op_abs_some]; rewrite (HX I); reflexivity].

Local Ltac fin_pure Hag :=
  apply ospec_ret; intros ? ? [-> _]; split; [apply fs_mv_refl|]; split; [fin_ag Hag| split; intros; reflexivity].

(** One operation on a handle at [again] 0 (1.4: MUniqA's rows take it and give it back). *)
Lemma ok_op_some : forall Y i g o s0, op_ok o -> 0 <= i <= 1 -> g_again g = 0 ->
  ospec ns (fun s mo => s = s0 /\ hci Y i (Some g) s mo) (run_op_p gops hops gfuel (Some g) o)
    (fun r s _ => fs_mv (gs_fs s0) (gs_fs s)
                  /\ (forall g', fst r = Some g' -> g_again g' = 0)
                  /\ (cj (alpha g) -> snd r = snd (op_abs_some dvalid vsnprintf o (alpha g)))
                  /\ (cj (alpha g) -> gx o (alpha g) ->
                      option_map alpha (fst r) = fst (op_abs_some dvalid vsnprintf o (alpha g)))).
Proof.
  intros Y i g o s0 Ho Hi Hag. pose proof PF80 as (PFD & PFF & PFC & PFS & PFT).
  assert (HK0 : 0 <= 0 <= KMAX) by (unfold KMAX; lia).
  assert (HK1 : 0 <= 1 <= KMAX) by (unfold KMAX; lia).
  assert (HK80 : 0 <= 80 <= KMAX) by (unfold KMAX; lia).
  destruct o; cbn [op_ok] in Ho; cbn [run_op_p run_op]; gzr.
  - (* GPutc *)
    eapply ospec_bind; [exact (ok_call 1 _ _ _ _ Y i g s0 (R r_putc c) (UW_PUTC c) HK1 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GPuts *)
    eapply ospec_bind; [apply ok_cell_zero|]. intros J. cbv beta. apply ospec_pure. intros ->.
    assert (Hk : 0 <= zlen (upto_nul (vla_bytes v [])) <= KMAX)
      by (unfold zlen, KMAX; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospec_bind;
      [exact (ok_call _ _ _ _ _ Y i g s0 (R r_puts (upto_nul (vla_bytes v []))) (UW_PUTS (upto_nul (vla_bytes v [])))
                Hk Hi Hag)|].
    after1. eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GFwrite *)
    destruct Ho as (Hsz & Hn & Hv).
    eapply ospec_bind; [apply ok_cell_zero|]. intros J. cbv beta. apply ospec_pure. intros ->.
    assert (Hb : sz * nitems <= zlen (vla_bytes v [])) by (unfold zlen; rewrite vla_len_eq by nia; lia).
    eapply ospec_bind;
      [exact (ok_call (sz * nitems) _ _ _ _ Y i g s0
                (R r_fwrite (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia))
                (UW_FWRITE (vla_bytes v []) sz nitems ltac:(lia) ltac:(lia) Hb ltac:(nia)) ltac:(unfold KMAX; nia)
                Hi Hag)|].
    after1. eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GRead (1.4: the stop flag is gzread's -1, pinned by its row) *)
    eapply ospec_bind; [apply ok_cell|]. intros J.
    eapply ospec_bind;
      [exact (ok_call2 sz _ _ _ _ Y i g s0 (R r_read sz ltac:(lia)) (UR ur_read_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Hag)|].
    intros [[f' r] x]. apply ospec_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HG). cbn [fst snd] in Ef, HR, HX.
    subst f'. cbv beta iota.
    eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->].
    fin_eq HR HX HG.
  - (* GSeek *)
    assert (Hp : offset <= POS_MAX) by (unfold POS_MAX; lia).
    eapply ospec_bind;
      [exact (ok_call (Z.max 0 offset) _ _ _ _ Y i g s0 (R r_seek offset whence Hp) (ULM ul_seek_ok offset whence Hp)
                ltac:(unfold KMAX; lia) Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [fin_ag HG|]. split; intros Hcj; [| intros _]; cbn [fst snd option_map op_abs_some].
    + rewrite (HR Hcj). reflexivity.
    + rewrite (HX Hcj). reflexivity.
  - (* GTell *) fin_pure Hag.
  - (* GGetc *)
    eapply ospec_bind; [exact (ok_call 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_ok) HK1 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GUngetc *)
    eapply ospec_bind; [exact (ok_call 1 _ _ _ _ Y i g s0 (R r_ungetc c) (UR ur_ungetc_ok c) HK1 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GGets *)
    eapply ospec_bind; [apply ok_cell|]. intros J.
    eapply ospec_bind;
      [exact (ok_call sz _ _ _ _ Y i g s0 (R r_gets sz ltac:(lia)) (UR ur_gets_ok sz ltac:(lia))
                ltac:(unfold KMAX; lia) Hi Hag)|].
    after1. eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [fin_ag HG|]. split; intros Hcj; [reflexivity|].
    intros Hg. cbn [fst option_map op_abs_some]. rewrite (HX Hg). reflexivity.
  - (* GSetparams *)
    eapply ospec_bind;
      [exact (ok_call 0 _ _ _ _ Y i g s0 (R r_setparams level strategy (proj1 Ho) (proj2 Ho))
                (UW_SETPARAMS level strategy (proj1 Ho) (proj2 Ho)) HK0 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GFlush *)
    eapply ospec_bind; [exact (ok_call 0 _ _ _ _ Y i g s0 (R r_flush flush) (UW_FLUSH flush) HK0 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GPrintfD *)
    eapply ospec_bind;
      [exact (ok_call 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFD value o Ho))
                (UW_PRINTF _ _ (fun o => PFD value o Ho)) HK80 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GPrintfF *)
    eapply ospec_bind;
      [exact (ok_call 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFF bits o Ho))
                (UW_PRINTF _ _ (fun o => PFF bits o Ho)) HK80 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GPrintfC *)
    eapply ospec_bind;
      [exact (ok_call 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFC c o Ho))
                (UW_PRINTF _ _ (fun o => PFC c o Ho)) HK80 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GPrintfS *)
    eapply ospec_bind; [apply ok_cell_zero|]. intros J. cbv beta. apply ospec_pure. intros ->.
    assert (HJ16 : zlen (upto_nul (vla_bytes v [])) <= 16)
      by (unfold zlen; pose proof (upto_nul_len (vla_bytes v [])); pose proof (vla_len v); lia).
    eapply ospec_bind;
      [exact (ok_call 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFS _ o HJ16))
                (UW_PRINTF _ _ (fun o => PFS _ o HJ16)) HK80 Hi Hag)|].
    after1. eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GPrintfFmt *)
    eapply ospec_bind; [apply ok_cell_zero|]. intros J. cbv beta. apply ospec_pure. intros ->.
    assert (HJ16 : zlen (vla_bytes v []) <= 16) by (unfold zlen; pose proof (vla_len v); lia).
    eapply ospec_bind;
      [exact (ok_call 80 _ _ _ _ Y i g s0 (R r_printf _ _ (fun o => PFT _ o HJ16))
                (UW_PRINTF _ _ (fun o => PFT _ o HJ16)) HK80 Hi Hag)|].
    after1. eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GOffset *)
    eapply ospec_bind; [exact (ok_move 0 _ _ Y i g s0 (R r_offset) HK0 Hi)|].
    intros x. apply ospec_pointwise. intros ? ? Hmv. apply ospec_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [fin_ag Hag| split; intros; reflexivity].
  - (* GRewind *)
    eapply ospec_bind; [exact (ok_call 0 _ _ _ _ Y i g s0 (R r_rewind) (ULM ul_rewind_ok) HK0 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [fin_ag HG|]. split; intros Hcj; [reflexivity|].
    intros _. cbn [fst option_map op_abs_some]. rewrite (HX (proj2 Hcj)). reflexivity.
  - (* GEof *) fin_pure Hag.
  - (* GDirect *)
    eapply ospec_bind; [exact (ok_call 0 _ _ _ _ Y i g s0 (R r_direct) (UR ur_direct_ok) HK0 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GBuffer *)
    eapply ospec_bind;
      [exact (ok_call 0 _ _ _ _ Y i g s0 (R r_buffer sz ltac:(lia)) (UL0 ul_buffer_ok sz ltac:(lia)) HK0 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_eq HR HX HG.
  - (* GError *) fin_pure Hag.
  - (* GClearerr *)
    eapply ospec_bind; [exact (ok_calli _ _ _ _ Y i g s0 (R r_clearerr) (ULM ul_clearerr_ok) Hi Hag)|].
    intros f'. apply ospec_pointwise. intros ? ? (Hmv & g' & Ef & HX & HG). subst f'.
    apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GFread *)
    eapply ospec_bind; [apply ok_cell|]. intros J.
    eapply ospec_bind;
      [exact (ok_call2 (sz * nitems) _ _ _ _ Y i g s0 (R r_fread sz nitems ltac:(lia) ltac:(lia) ltac:(nia))
                (UR ur_fread_ok sz nitems ltac:(lia) ltac:(lia) ltac:(nia)) ltac:(unfold KMAX; nia) Hi Hag)|].
    intros [[f' r] x]. apply ospec_pointwise. intros ? ? (Hmv & g' & Ef & HR & HX & HG). cbn [fst snd] in Ef, HR, HX.
    subst f'. cbv beta iota.
    eapply ospec_bind; [apply ok_vclose|]. intros u. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GGetc_ *)
    eapply ospec_bind; [exact (ok_call 1 _ _ _ _ Y i g s0 (R r_getc) (UR ur_getc_ok) HK1 Hi Hag)|].
    after1. apply ospec_ret. intros ? ? [-> ->]. fin_x HX HG.
  - (* GClose *)
    eapply ospec_bind; [exact (ok_close_mv Y i g s0 ltac:(lia))|].
    intros [x1 x2]. apply ospec_pointwise. intros ? ? Hmv. cbv beta iota. apply ospec_ret. intros ? ? [-> ->].
    split; [exact Hmv|]. split; [intros g0 E0; cbn [fst] in E0; discriminate E0| split; intros; reflexivity].
  - (* GVersion *) fin_pure Hag.
  - (* GCompileFlags *) fin_pure Hag.
  - (* GCrcTable *) fin_pure Hag.
  - (* GZError *) fin_pure Hag.
Qed.

(** One operation, from [hci]: MHarness's [hci] afterwards, the file system's move, and the operation's abstract
    step (the stop flag pinned when the handle is at LOOK with start 0; the handle too when gzgets finds nothing
    in [out]). *)
Lemma ok_op : forall Y i f o s0, op_ok o -> 0 <= i <= 1 -> (forall g, f = Some g -> g_again g = 0) ->
  ospec ns (fun s mo => s = s0 /\ hci Y i f s mo) (run_op_p gops hops gfuel f o)
    (fun r s mo => hci Y (i + 1) (fst r) s mo /\ fs_mv (gs_fs s0) (gs_fs s)
       /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None)
       /\ (ocj (option_map alpha f) -> snd r = snd (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ (ocj (option_map alpha f) -> ogx o (option_map alpha f) ->
           option_map alpha (fst r) = fst (op_abs dvalid vsnprintf o (option_map alpha f)))
       /\ (forall g', fst r = Some g' -> g_again g' = 0)).
Proof.
  intros Y i f o s0 Ho Hi Hag. apply ospec_conj.
  - eapply ospec_pre;
      [apply (ospec_of_mspec_fo ns); [exact NS_FO|
         exact (h_run_op_p dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                  d_end i_init2 i_inflate i_reset i_end gfuel out ROWS PF80 OB WMAX WC WMAX_nn Y i f o Ho Hi)]|].
    intros s mo [_ H]. exact H.
  - destruct f as [g|].
    + eapply ospec_post; [exact (ok_op_some Y i g o s0 Ho Hi (Hag g eq_refl))|].
      intros r s mo (Hmv & Hag1 & Hst & Hal). split; [exact Hmv|]. split; [intros E; discriminate E|].
      split; [exact Hst|]. split; [exact Hal| exact Hag1].
    + eapply ospec_pre; [eapply ospec_post; [exact (ok_op_none o s0)|]|].
      * intros r s mo [-> ->]. split; [apply fs_mv_refl|]. split; [intros _; split; reflexivity|].
        split; [intros; reflexivity|]. split; [intros; reflexivity|]. intros g' E. cbn [fst] in E. discriminate E.
      * intros s mo [-> _]. reflexivity.
Qed.

(** The call's (at most two) operations from gzopen's handle (or NULL): [run_ops_abs]'s stop flag. *)
Lemma ok_ops : forall Y os f s0, Forall op_ok os -> (length os <= 2)%nat ->
  (forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0 /\ g_again g = 0) ->
  ospec ns (fun s mo => s = s0 /\ hci Y 0 f s mo) (run_ops_p gops hops gfuel f os)
    (fun r s mo => hci Y 2 (fst r) s mo /\ snd r = run_ops_abs dvalid vsnprintf (option_map alpha f) os
                   /\ fs_mv (gs_fs s0) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s0 /\ fst r = None)).
Proof.
  intros Y os f s0 Hok Hlen Hf.
  assert (Hcj : ocj (option_map alpha f)) by (destruct f as [g|]; [exact (proj1 (Hf g eq_refl))| exact I]).
  assert (Hag0 : forall g, f = Some g -> g_again g = 0) by (intros g E; exact (proj2 (proj2 (Hf g E)))).
  assert (Hgx : forall o, ogx o (option_map alpha f)).
  { intros o. destruct f as [g|]; [|exact I].
    destruct o; cbn [ogx gx option_map]; first [exact I| exact (proj1 (proj2 (Hf g eq_refl)))]. }
  assert (Hmono : forall j f' s mo, 0 <= j <= 2 -> hci Y j f' s mo -> hci Y 2 f' s mo)
    by (intros j f' s mo Hj H; exact (hci_mono dblocks iblocks dsinv obound OB WMAX WMAX_nn Y j 2 f' s mo Hj H)).
  destruct os as [|o1 [|o2 [|o3 os]]]; cbn [length] in Hlen; [| | | lia].
  - (* no operation *)
    cbn [run_ops_p]. gzr. apply ospec_ret. intros s mo [-> Hc]. cbn [fst snd run_ops_abs].
    split; [exact (Hmono 0 f s0 mo ltac:(lia) Hc)|]. split; [reflexivity|].
    split; [apply fs_mv_refl| intros E; split; [reflexivity| exact E]].
  - (* one *)
    inversion Hok as [|? ? Ho1 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospec_bind; [apply (ok_op Y 0 f o1 s0 Ho1); [lia| exact Hag0]|].
    intros [f1 st1]. apply ospec_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & _).
    cbn [fst snd] in Hc1, Hn1, Hst1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| exact Hn1].
    + cbn [run_ops_p]. gzr. apply ospec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| exact Hn1].
  - (* two *)
    inversion Hok as [|? ? Ho1 Hok']; subst. inversion Hok' as [|? ? Ho2 _]; subst.
    cbn [run_ops_p]. gzr.
    eapply ospec_bind; [apply (ok_op Y 0 f o1 s0 Ho1); [lia| exact Hag0]|].
    intros [f1 st1]. apply ospec_pointwise. intros s1 mo1 (Hc1 & Hmv1 & Hn1 & Hst1 & Hal1 & Hag1).
    cbn [fst snd] in Hc1, Hn1, Hst1, Hal1, Hag1. cbv beta iota. rewrite (Hst1 Hcj). cbn [run_ops_abs].
    destruct (snd (op_abs dvalid vsnprintf o1 (option_map alpha f))).
    + apply ospec_ret. intros s mo [-> ->]. cbn [fst snd].
      split; [exact (Hmono 1 f1 s1 mo1 ltac:(lia) Hc1)|]. split; [reflexivity|]. split; [exact Hmv1| exact Hn1].
    + rewrite <- (Hal1 Hcj (Hgx o1)).
      assert (Hcj1 : ocj (option_map alpha f1)) by (rewrite (Hal1 Hcj (Hgx o1)); apply ocj_op; exact Hcj).
      eapply ospec_bind;
        [eapply ospec_pre; [apply (ok_op Y 1 f1 o2 s1 Ho2); [lia| exact Hag1]|
                            intros s mo [-> ->]; split; [reflexivity| exact Hc1]]|].
      intros [f2 st2]. apply ospec_pointwise. intros s2 mo2 (Hc2 & Hmv2 & Hn2 & Hst2 & _).
      cbn [fst snd] in Hc2, Hn2, Hst2. cbv beta iota. rewrite (Hst2 Hcj1).
      assert (Hn12 : f = None -> gs_fs s2 = gs_fs s0 /\ f2 = None).
      { intros E. destruct (Hn1 E) as [E1 E2]. destruct (Hn2 E2) as [E3 E4]. split; [rewrite E3; exact E1| exact E4]. }
      destruct (snd (op_abs dvalid vsnprintf o2 (option_map alpha f1))).
      * apply ospec_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| exact Hn12].
      * cbn [run_ops_p]. gzr. apply ospec_ret. intros s mo [-> ->]. cbn [fst snd].
        split; [exact Hc2|]. split; [reflexivity|]. split; [exact (fs_mv_trans _ _ _ Hmv1 Hmv2)| exact Hn12].
Qed.

(* ------------------------------------------------------------------------- *)
(* gzopen, gzclose, the remove                                               *)
(* ------------------------------------------------------------------------- *)

(** gzopen from lps's starting table: [hci] at 0 operations (MHarness's [h_fuzz_one]'s step), and the file system
    as gzopen_s says. *)
Lemma ok_open : forall Y mode s2, gs_fds s2 = md_fds0 -> fs_under (gs_fs s2) GZP = false ->
  (forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = []) ->
  ospec ns (fun s mo => s = s2 /\ own_g Y s mo) (gzopen gops GZIO_NAME mode)
    (fun f s mo => hci Y 0 f s mo
                   /\ (gs_fs s = gs_fs s2 \/ (fs_under (gs_fs s2) GZP = false /\ gs_fs s = fs_set (gs_fs s2) GZP []))).
Proof.
  intros Y mode s2 Hfds2 Hfs2 Hemp2.
  assert (Ha : 3 <= bv_unsigned (alloc_fd (gs_fds s2)) <= 4096).
  { rewrite Hfds2, h_alloc0. change (bv_unsigned (wz 3)) with 3. lia. }
  assert (Hob : forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= CAPV OB WMAX).
  { intros g Hs Hn Hk. pose proof (OB0 g Hs Hn Hk). unfold CAPV. lia. }
  pose proof (R r_open Y (CAPV OB WMAX) GZIO_NAME mode s2 h_gzp_ok h_gzn_bytes h_gzn_len Ha
                ltac:(rewrite Hfds2; reflexivity) Hemp2 (proj1 (fsok_of_notunder _ Hfs2)) Hob CAP) as Hopen.
  eapply ospec_post; [apply (ospec_of_mspec ns); [exact ns_sub_h| exact Hopen]|].
  intros f s3 mo3 (Ho3 & Hok & Hfs3 & Hsome & Hnone). fold GZP in Hfs3, Hsome.
  split; [|exact Hfs3].
  split; [exact Ho3|]. destruct f as [g|].
  - destruct (Hsome g eq_refl) as (Hfd & Hon & (e & Ef) & Hu & Hsz & Hsk & Hfl).
    rewrite Hfds2, h_alloc0 in Hfd, Ef. change (bv_unsigned (wz 3)) with 3 in Hfd.
    destruct Hok as [_ Hok]. destruct (Hok g eq_refl) as [Hused Hx].
    split; [exact Hfd|]. split; [rewrite <- Hfd; exact Hon|]. split; [exists e; exact Ef|].
    split; [destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hu| rewrite h_under_set; exact Hu]|].
    split; [lia|]. split; [lia|].
    intros Hw. pose proof (proj2 Ho3) as Hh. apply h_ok_Some in Hh as (_ & Hwr & _).
    destruct (Hwr Hw) as [[Hfresh _] _]. destruct (Hfresh Hsz) as [Hain _].
    pose proof (OB0 g Hsz Hain Hsk). rewrite Hfd in Hfl. lia.
  - split; [rewrite (Hnone eq_refl); exact Hfds2|].
    destruct Hfs3 as [E|(U & E)]; rewrite E; [exact Hfs2| rewrite h_under_set; exact U].
Qed.

(** gzclose after the operations: [hinv], the file system moved only at the temp file's name, not at all on NULL. *)
Lemma ok_gzclose : forall Y f s4,
  ospec ns (fun s mo => s = s4 /\ hci Y 2 f s mo) (gzclose gops gfuel f)
    (fun _ s mo => hinv Y s mo /\ fs_mv (gs_fs s4) (gs_fs s) /\ (f = None -> gs_fs s = gs_fs s4)).
Proof.
  intros Y f s4. apply ospec_conj.
  - eapply ospec_post;
      [eapply ospec_pre;
         [apply (ospec_of_mspec_fo ns); [exact NS_FO|
            exact (hci_close dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                     d_end i_init2 i_inflate i_reset i_end gfuel ROWS OB WMAX WC WMAX_nn Y 2 f ltac:(lia))]|
          intros s mo [_ H]; exact H]|].
    intros _ s mo (Ho & Hf & Hu). split; [exact Ho| split; [exact Hf| apply fsok_of_notunder; exact Hu]].
  - destruct f as [g|].
    + eapply ospec_post; [exact (ok_close_mv Y 2 g s4 ltac:(lia))|].
      intros r s mo Hmv. split; [exact Hmv| intros E; discriminate E].
    + cbn [gzclose]. gzr. apply ospec_ret. intros s mo [-> _]. split; [apply fs_mv_refl| intros _; reflexivity].
Qed.

(** unlinkat(name, 0) on a file at forced_only, no fd on it: 0, the file removed. *)
Lemma ok_unlink_rm : forall X s0 d, fd_names_path (gs_fds s0) GZP = false -> fs_under (gs_fs s0) GZP = false ->
  fs_lookup (gs_fs s0) GZP = Some d ->
  ospec ns (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat GZIO_NAME 0)
    (fun v s _ => v = 0 /\ s = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0).
Proof.
  intros X s0 d Hn U L. unfold g_unlinkat.
  eapply ospec_bind; [apply ospec_get|]. intros s1. apply ospec_pointwise. intros s2 mo2 [E1 [E2 Ho]].
  subst s1. subst s2. cbv zeta. fold GZP.
  replace (0 =? AT_REMOVEDIR) with false by reflexivity.
  replace (unlink_guard s0 GZP false) with false by (unfold unlink_guard; symmetry; rewrite U; exact Hn).
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply ospec_bind with (Q1 := fun v s _ => v = 0 /\ s = s0).
  - apply ospec_sys. intros s mo rsp mo' evs v [-> ->] Hst Hd.
    apply NS_FO in Hst. apply nstep_fo_unlinkat in Hst. unfold unlink_res_fo in Hst. cbv beta zeta in Hst.
    rewrite EFS, U, L in Hst. cbv iota in Hst. rewrite EF, Hn in Hst. cbv iota in Hst.
    injection Hst as E1 E2 E3. subst rsp.
    assert (Hv : Some v = Some 0) by (rewrite <- Hd; exact h_dec_val0). injection Hv as ->.
    split; reflexivity.
  - intros v. apply ospec_pointwise. intros s mo [-> ->].
    replace (0 =? 0) with true by reflexivity.
    eapply ospec_bind
      with (Q1 := fun _ s' _ => s' = set_ghost (gs_fds s0) (fs_remove (gs_fs s0) GZP) s0);
      [apply ospec_upd; intros s' mo' [-> _]; reflexivity|].
    intros u. apply ospec_ret. intros s' mo' ->. split; reflexivity.
Qed.

(** musl's remove of the temp file from lps's starting table: the file removed, or, on an implied directory,
    nothing changed. *)
Lemma ok_remove : forall X s0, gs_fds s0 = md_fds0 -> fs_under (gs_fs s0) GZP = false ->
  (fs_under (gs_fs s0) GZP = false -> exists d, fs_lookup (gs_fs s0) GZP = Some d) ->
  ospec ns (fun s mo => s = s0 /\ own_g X s mo) (remove_path gops hops GZIO_NAME)
    (fun _ s _ => gs_fds s = md_fds0
                  /\ gs_fs s = if fs_under (gs_fs s0) GZP then gs_fs s0 else fs_remove (gs_fs s0) GZP).
Proof.
  intros X s0 Hfds Hu Hex. unfold remove_path. cbn [h_unlinkat hzops]. gzr.
  destruct (fs_under (gs_fs s0) GZP) eqn:U.
  - exfalso. congruence.
  - destruct (Hex eq_refl) as [d L].
    eapply ospec_bind; [exact (ok_unlink_rm X s0 d ltac:(rewrite Hfds; reflexivity) U L)|].
    intros r. apply ospec_pointwise. intros s mo [-> ->].
    replace (0 =? - EISDIR_N) with false by reflexivity.
    apply ospec_ret. intros s' mo' [-> _]. cbn [gs_fds gs_fs set_ghost]. split; [exact Hfds| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* One call                                                                  *)
(* ------------------------------------------------------------------------- *)

(** Every Ok path of one patched call from [hinv]: [call_abs]'s result, lps's starting fd table, [fs_end]'s file
    system, and [hinv] again. *)
Theorem ok_fuzz_one : forall Y d s0, Forall (fun b => 0 <= b < 256) d ->
  ospec ns (fun s mo => s = s0 /\ hinv Y s mo) (fuzz_one_p gops hops gfuel d)
    (fun r s mo => r = call_abs dvalid vsnprintf d (gs_fs s0) /\ gs_fds s = md_fds0 /\ gs_fs s = fs_end (gs_fs s0)
                   /\ hinv Y s mo).
Proof.
  intros Y d s0 Hd. destruct (dec_plan_ok d Hd) as [Hops Hlen].
  apply ospec_pointwise. intros s mo [<- Hinv]. pose proof Hinv as (Ho & Hfds & Hfs).
  unfold fuzz_one_p, call_abs, fs_end. gzr.
  set (mode := upto_nul (vla_bytes (p_mode (dec_plan d)) [])).
  (* the sealed mkstemp *)
  eapply ospec_bind;
    [eapply ospec_pre;
       [apply (ospec_of_mspec_fo ns); [exact NS_FO|
          exact (h_c_mkstemp strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                   i_end Y s Hfds)]|
        intros s' mo' [-> ->]; split; [reflexivity| exact Ho]]|].
  intros rfd. apply ospec_pointwise. intros s1 mo1 (Ho1 & [(U & -> & Es1) | (U & (e & ->) & Es1)]); cbv beta iota.
  - (* the temp file created; its fd closed *)
    subst s1.
    assert (Hl3 : fd_lookup (gs_fds (open_ghost GZP MKF 3 s)) (wz 3) = Some (open_entry GZP MKF))
      by (unfold open_ghost; cbn [gs_fds set_ghost]; rewrite Hfds; reflexivity).
    eapply ospec_bind;
      [eapply ospec_pre;
         [apply (ospec_of_mspec_fo ns); [exact NS_FO|
            exact (h_c_close3 strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                     i_end Y (open_entry GZP MKF) (open_ghost GZP MKF 3 s) Hl3)]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho1]]|].
    intros u. apply ospec_pointwise. intros s2 mo2 [Ho2 Es2]. unfold fuzz_rest_p. gzr. cbv beta zeta.
    assert (Hfds2 : gs_fds s2 = md_fds0).
    { rewrite Es2. unfold close_ghost, open_ghost. cbn [gs_fds set_ghost]. rewrite Hfds.
      apply md_remove_insert. exact h_lookup0. }
    assert (Hfs2 : gs_fs s2 = fs_set (gs_fs s) GZP []) by (rewrite Es2; reflexivity).
    assert (Hu2 : fs_under (gs_fs s2) GZP = false) by (rewrite Hfs2, h_under_set; exact U).
    assert (Hl2 : fs_lookup (gs_fs s2) GZP = Some []) by (rewrite Hfs2; apply h_lookup_set_self).
    assert (Hok2 : gz_fs_ok (gs_fs s2)) by (apply fsok_of_notunder; exact Hu2).
    assert (Hemp2 : forall dd, fs_lookup (gs_fs s2) GZP = Some dd -> dd = [])
      by (intros dd E; rewrite Hl2 in E; injection E as <-; reflexivity).
    (* the mode cell, gzopen *)
    eapply ospec_bind; [apply ok_cell_zero|]. intros m. cbv beta. apply ospec_pure. intros Em. fold mode in Em.
    subst m.
    eapply ospec_bind.
    { eapply ospec_pre;
        [apply ospec_conj;
           [ exact (ok_open Y mode s2 Hfds2 Hu2 Hemp2)
           | exact (ok_gzopen strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                      i_end ns NS_FO U_MALLOC Y mode s2 Hfds2 (fun E => ltac:(rewrite Hu2 in E; discriminate E))
                      (fun _ => Hl2)) ]|].
      intros s' mo' [-> ->]. split; [reflexivity| exact Ho2]. }
    intros f. apply ospec_pointwise. intros s3 mo3 [[Hc3 Hfs3] [Habs Hag3]]. rewrite Hu2 in Habs.
    assert (Hfr : forall g, f = Some g -> cj (alpha g) /\ c_have (alpha g) = 0 /\ g_again g = 0).
    { intros g Eg. pose proof (Hag3 g Eg) as Ha. subst f.
      destruct (gzopen_abs_fresh _ _ _ (eq_sym Habs)) as [H1 H2]. split; [exact H1| split; [exact H2| exact Ha]]. }
    (* the operations *)
    eapply ospec_bind;
      [eapply ospec_pre; [exact (ok_ops Y (p_ops (dec_plan d)) f s3 Hops Hlen Hfr)|
                          intros s' mo' [-> ->]; split; [reflexivity| exact Hc3]]|].
    intros [f' stop]. apply ospec_pointwise. intros s4 mo4 (Hc4 & Hst & Hmv4 & _). cbn [fst snd] in Hc4, Hst.
    cbv beta iota.
    (* gzclose *)
    eapply ospec_bind; [eapply ospec_pre; [exact (ok_gzclose Y f' s4)| intros s' mo' [-> ->]; split; [reflexivity| exact Hc4]]|].
    intros r. apply ospec_pointwise. intros s5 mo5 (Hinv5 & Hmv5 & _). pose proof Hinv5 as (Ho5 & Hfds5 & Hok5).
    assert (Hmv3 : fs_mv (gs_fs s2) (gs_fs s3)).
    { destruct Hfs3 as [E|(_ & E)]; [left; exact E| right; exists []; exact E]. }
    destruct (fs_mv_set (gs_fs s) [] (gs_fs s5)
                ltac:(rewrite <- Hfs2; exact (fs_mv_trans _ _ _ (fs_mv_trans _ _ _ Hmv3 Hmv4) Hmv5))) as [d' E5].
    assert (Hu5 : fs_under (gs_fs s5) GZP = false) by (rewrite E5, h_under_set; exact U).
    assert (Hex5 : fs_under (gs_fs s5) GZP = false -> exists d0, fs_lookup (gs_fs s5) GZP = Some d0)
      by (intros _; exists d'; rewrite E5; apply h_lookup_set_self).
    (* the remove *)
    eapply ospec_bind;
      [eapply ospec_pre;
         [apply ospec_conj;
            [ exact (ok_remove Y s5 Hfds5 Hu5 Hex5)
            | apply (ospec_of_mspec_fo ns); [exact NS_FO|
                exact (h_remove strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                         i_end out Y s5 Hfds5 Hu5)] ]|
          intros s' mo' [-> ->]; split; [reflexivity| exact Ho5]]|].
    intros r2. apply ospec_pointwise. intros s6 mo6 [[Hfds6 Hfs6] Hinv6]. rewrite Hu5 in Hfs6.
    eapply ospec_bind; [apply ok_vclose|]. intros u2. apply ospec_ret. intros s' mo' [-> ->].
    split; [rewrite Hst, Habs, U; reflexivity|]. split; [exact Hfds6|]. split; [|exact Hinv6].
    rewrite U, Hfs6, E5. apply fs_remove_set_any.
  - (* an implied directory: the create refused, the call returns 0 at once (patch 05) *)
    subst s1. apply ospec_ret. intros s' mo' [-> ->].
    rewrite U. split; [reflexivity|]. split; [exact Hfds|]. split; [reflexivity|]. split; [exact Ho1|].
    split; [exact Hfds| exact Hfs].
Qed.

(** (A1)'s uniqueness at this instance: two Ok paths of one patched call from [hinv] states whose kernels hold the
    same file system end with the same result, the same fd table and the same file system. *)
Theorem gz_harness_unique : forall Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2',
  Forall (fun b => 0 <= b < 256) d -> hinv Y1 s1 mo1 -> hinv Y2 s2 mo2 ->
  m_fds mo1 = m_fds mo2 -> m_fs mo1 = m_fs mo2 ->
  hpath gops hops gfuel ns d s1 mo1 r1 s1' mo1' -> hpath gops hops gfuel ns d s2 mo2 r2 s2' mo2' ->
  r1 = r2 /\ m_fds mo1' = m_fds mo2' /\ m_fs mo1' = m_fs mo2'.
Proof.
  intros Y1 Y2 d s1 s2 mo1 mo2 r1 r2 s1' s2' mo1' mo2' Hd H1 H2 _ Efs P1 P2.
  destruct (ok_fuzz_one Y1 d s1 Hd s1 mo1 [] r1 s1' mo1' (conj eq_refl H1) P1) as (R1 & F1 & S1 & I1).
  destruct (ok_fuzz_one Y2 d s2 Hd s2 mo2 [] r2 s2' mo2' (conj eq_refl H2) P2) as (R2 & F2 & S2 & I2).
  destruct (own_g_ghost _ _ _ (proj1 H1)) as [_ G1]. destruct (own_g_ghost _ _ _ (proj1 H2)) as [_ G2].
  destruct (own_g_ghost _ _ _ (proj1 I1)) as [G1f G1s]. destruct (own_g_ghost _ _ _ (proj1 I2)) as [G2f G2s].
  assert (E : gs_fs s1 = gs_fs s2) by (rewrite <- G1, <- G2; exact Efs).
  split; [rewrite R1, R2, E; reflexivity|].
  split; [rewrite G1f, G2f, F1, F2; reflexivity| rewrite G1s, G2s, S1, S2, E; reflexivity].
Qed.

End Harn.
