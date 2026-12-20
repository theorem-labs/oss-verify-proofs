(** * GzR.GzWriteApiE — the write API's contracts with lps's write answers, plain (HNE-3      DRAFT;        ,
      2026-11-03; gzio row 1 at alloc_forced_cfg)

    g-residue's INTERIM write statements (GzR.GzHarnessG: GzContracts' gzfwrite / gzputc / gzputs / gzflush /
    gzsetparams text at [api_okG] / [rapiG]) with write errors:
    - the handle ([wpre]) is live with [api_okG], or a failed write's with err still set; every write API returns at
      once on the latter (its err test);
    - the post ([rapiE]) is [rapiG], or an error result ([rerrE]): the
      API error clause of                22:20Z item 4 with 22:49Z (b)'s seek ([oerr], its OERR), the handle live or
      finished with nothing pending ([wfin]), and what the internal calls promise of it ([werr]);
    - gzclose_w ([gzclose_w_stmtE]) takes a live handle or a failed one, err set or cleared by gzclearerr
      ([wclose_ok]), or one whose caller's buffer went stale in the large branch's failed round (CVE-2026-85091:
             's persist-2045;     , g-residue 2026-11-03: [wstale], its direct-mode buffer placed by
      [stale_src_ok]).
    Written in GzHarnessG's section shape, so that it can move into R0's files word for word. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts GzContractsE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadCallsG.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ErrE.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).

(** An API call's error result [g'] from the entry handle [g] (              's OERR, GzADrv.GzuWBh): err set and not
    Z_BUF_ERROR (gzseek reads Z_BUF_ERROR as no error); the seek cleared once the buffers exist, or as on entry (an
    argument check fails before gz_seek_pending runs). *)
Definition oerr (g g' : G) : Prop :=
  err_set (g_err g') /\ ((g_size g' <> 0 -> g_seek g' = 0) \/ g_seek g' = g_seek g).

(** What a write handle keeps through a failed write: [oerr], writing, the internal calls' handle facts, and
    [GzContractsE.src_err] (no caller buffer pending and room, or the large branch's pending buffer). *)
Definition werr (g g' : G) : Prop :=
  oerr g g' /\ g_mode g' = GZ_WRITE /\ fresh_ok g' /\ msg_ok g' /\ out_ok g' /\ src_err g'
  (* zlib 1.4 (A) (g-residue 17:23Z; TL 17:26Z YES on condition): APPENDED.  1.4's API entries refuse a handle only
     when err is set AND [again] is 0 (GzWrite.not_writing), so a failed write's handle must have again 0 to be
     refused as 1.3.1 refused it.  Every failure that reaches a werr result leaves it 0: gz_comp_stmtE1 /
     gz_zero_stmtE / gz_write_stmtE's again lines (write_spec_e has no EAGAIN); a gz_init failure leaves size 0, and
     its caller returns that handle as a live result instead. *)
  /\ g_again g' = 0.

End ErrE.

Section ApiE.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
(** A write handle's fd is open for writing (GzContracts.wr_okf's). *)
Variable wr_ok : St -> Z -> Prop.
(**       lps refuses an n-byte write on fd ([GzCalleesE.wr_refused]). *)
Variable wr_refused : St -> Z -> Z -> Prop.

Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).
Local Notation gzh := (gzf segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation gzhe := (gzf_e segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (rapiG segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rfile := (res_file segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** A failed write's handle at [file]: live ([gzf]), or its stream finished by a Z_FINISH call whose write-out then
    failed, with nothing pending and no seek ([GzContractsE.comp_fin]'s right side, after gz_seek_pending). *)
Definition wfin (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzh s m file f \/ (gzhe s m file f /\ forall g, f = Some g -> s_ain (g_strm g) = 0 /\ g_seek g = 0).

(**      (g-residue, 2026-11-03): a failed large write's handle, its caller's buffer stale (gz_write's failure arm),
    at [gzf_e] with what gzclose_w's retry needs ([GzContractsE.stale_ok], and in direct mode
    [GzContractsE.stale_map1], F3 (a')) and no seek. *)
Definition stale_h (s : St) (m : mem) (file : Z) (g : G) : Prop :=
  in_short g = true /\ g_size g <> 0 /\ stale_ok wr_refused s g /\ g_seek g = 0 /\ s_ain (g_strm g) < 2 ^ 31
  /\ stale_map1 segs m file g.

Definition wstale (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  gzhe s m file f /\ forall g, f = Some g -> stale_h s m file g.

(**       a failed write's handle as an API returns it: [wfin], or stale. *)
Definition wfin_s (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  wfin s m file f \/ wstale s m file f.

(** A write API's handle: live with [api_okG], or a failed write's with err still set and no caller buffer pending,
    with room (the stale buffer of the large branch's failed round is persist-2045's open case: a frame pushed
    below it may overwrite the bytes the model still holds). *)
Definition wpre (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  (gzh s m file f /\ api_okG f) \/ (wfin s m file f /\ forall g, f = Some g -> werr g g /\ src_ok g /\ room_ok g).

(** A write API's error result: the value in a0 (a signed word), [gz_step], the handle at [wfin] with [werr]. *)
Definition rerrE (f : option G) (k file : Z) (r : option G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ gz_step f (fst r) k /\ wfin_s s' m' file (fst r)
  /\ exists g g', f = Some g /\ fst r = Some g' /\ werr g g'.

(** A write API's result: [rapiG] (live, as g-residue's INTERIM statements have it), or [rerrE]. *)
Definition rapiE (f : option G) (k file : Z) (r : option G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  rapi f k file r s' m' a0' \/ rerrE f k file r s' m' a0'.

(** gzfwrite(buf, size, nitems, file). *)
Definition gzfwrite_stmtE : Prop :=
  forall (f : option G) (file Bf size nitems : Z) (bs : list Z),
  0 <= size -> 0 <= nitems -> size * nitems < 2 ^ 31 -> zlen bs = size * nitems ->
  gz_room f (size * nitems) ->
  gzc FGzfwrite f (gzfwrite gops gfuel bs size nitems f) [] fst
    (fun _ s m sp a0 a1 a2 a3 _ _ _ _ =>
       bytes_at segs m Bf (gz_bytes bs) /\ Forall (fun c => 0 <= c < 256) bs
       /\ a0 = wz Bf /\ a1 = wz size /\ a2 = wz nitems /\ wpre s m file f /\ a3 = wz file /\ wr_okf wr_ok s f
       /\ bv_unsigned sp <= Bf /\ 0 < Bf /\ Bf + zlen bs < 2 ^ 63)
    (rapiE f (size * nitems) file).

(** gzputc(file, c). *)
Definition gzputc_stmtE : Prop :=
  forall (f : option G) (file c : Z),
  in_int c -> gz_room f 1 ->
  gzc FGzputc f (gzputc gops gfuel f c) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => wpre s m file f /\ a0 = wz file /\ a1 = gzw c /\ wr_okf wr_ok s f)
    (rapiE f 1 file).

(** gzputs(file, s), [s] a C string at [P] in the caller's frame. *)
Definition gzputs_stmtE : Prop :=
  forall (f : option G) (file P : Z) (str : list Z),
  zlen str < 2 ^ 31 -> gz_room f (zlen str) ->
  gzc FGzputs f (gzputs gops gfuel f str) [] fst
    (fun _ s m sp a0 a1 _ _ _ _ _ _ => wpre s m file f /\ a0 = wz file /\ cstr segs m P str /\ a1 = wz P
                                        /\ bv_unsigned sp <= P /\ wr_okf wr_ok s f
                                        /\ (exists sl, bytes_at segs m (P + zlen str + 1) sl
                                                        /\ (- (P + zlen str + 1)) mod 8 <= Z.of_nat (length sl))
                                        /\ 0 < P /\ P + zlen str < 2 ^ 63)
    (rapiE f (zlen str) file).

(** gzflush(file, flush). *)
Definition gzflush_stmtE : Prop :=
  forall (f : option G) (file flush : Z),
  in_int flush -> gz_room f 0 ->
  gzc FGzflush f (gzflush gops gfuel f flush) [] fst
    (fun _ s m _ a0 a1 _ _ _ _ _ _ => wpre s m file f /\ a0 = wz file /\ a1 = gzw flush /\ wr_okf wr_ok s f)
    (rapiE f 0 file).

(** gzsetparams(file, level, strategy). *)
Definition gzsetparams_stmtE : Prop :=
  forall (f : option G) (file level strategy : Z),
  in_int level -> in_int strategy -> gz_room f 0 ->
  gzc FGzsetparams f (gzsetparams gops gfuel f level strategy) [] fst
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ => wpre s m file f /\ a0 = wz file /\ a1 = gzw level /\ a2 = gzw strategy
                                       /\ wr_okf wr_ok s f)
    (rapiE f 0 file).

(** gzclose_w's handle (               22:20Z item 4: weaker than the API post, no err clause, since gzclearerr may
    have set err back to Z_OK): live with [api_okG], or a failed write's at [wfin] with no caller buffer pending. *)
Definition wclose_ok (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  (gzh s m file f /\ api_okG f)
  \/ (wfin s m file f /\ forall g, f = Some g -> fresh_ok g /\ msg_ok g /\ out_ok g /\ src_ok g /\ room_ok g)
  \/ (wstale s m file f /\ forall g, f = Some g -> fresh_ok g /\ msg_ok g /\ out_ok g).

(**       a stale direct-mode handle's next_in, as gzclose_w's retry reads it ([stale_map1]: the range inside user
    space, wherever it lies). F3 (a') (g-residue 13:07Z; TL 13:52Z): the retry's write is refused from the fd and
    the length alone and reads no byte of the buffer ([GzCalleesE.write_spec_r]), so frames pushed over the dead
    buffer change nothing that matters; was: mapped writable (F3 (a)); before F3: at or above [sp], or below
    gzclose_w's whole stack, with its bytes. [sp] is kept for the callers' shape. next_in is the cell's WORD (the text
    over [ni : Z] asked it of [ni + 2^64] too; g-residue 13:07Z). *)
Definition stale_src_ok (m : mem) (sp : word) (file : Z) (f : option G) : Prop :=
  forall g, f = Some g -> in_short g = true -> stale_map1 segs m file g.

(**      on k1r (g-residue, 2026-11-03 13:2xZ; TL 13:12Z item 3 (vi)): [wclose_ok] without its stale arm, the text
    before     , for the gzclose forms that take no stale handle (GzR.GzFailContractsE's [gzclose_stmtF], GzH's
    GZCLOSEF). It needs no [wr_refused], and [stale_src_ok] holds of it at once: both arms have no caller's buffer
    pending ([src_ok]), so the handle is not short. *)
Definition wclose_ok0 (s : St) (m : mem) (file : Z) (f : option G) : Prop :=
  (gzh s m file f /\ api_okG f)
  \/ (wfin s m file f /\ forall g, f = Some g -> fresh_ok g /\ msg_ok g /\ out_ok g /\ src_ok g /\ room_ok g).

Lemma wclose_ok0_ok : forall s m file f, wclose_ok0 s m file f -> wclose_ok s m file f.
Proof. intros s m file f [H|H]; [left; exact H| right; left; exact H]. Qed.

Lemma src_ok_long_a : forall (g : G), src_ok g -> in_short g = false.
Proof.
  intros g H. unfold in_short. destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [E|E].
  - rewrite E. destruct (s_src (g_strm g)); reflexivity.
  - destruct (H E) as [off Eo]. rewrite Eo. reflexivity.
Qed.

Lemma wclose_ok0_src : forall s m sp file f, wclose_ok0 s m file f -> stale_src_ok m sp file f.
Proof.
  intros s m sp file f H g E Hsh. exfalso.
  destruct H as [(_ & Ha) | (_ & Hb)].
  - destruct (Ha g E) as (S & _). rewrite (src_ok_long_a g S) in Hsh. discriminate.
  - destruct (Hb g E) as (_ & _ & _ & S & _). rewrite (src_ok_long_a g S) in Hsh. discriminate.
Qed.

(** F3 (a'): every handle gzclose_w takes has [stale_src_ok] (the stale arm carries it, [stale_h]'s last part). *)
Lemma wclose_ok_src : forall s m sp file f, wclose_ok s m file f -> stale_src_ok m sp file f.
Proof.
  intros s m sp file f [H|[H|((_ & Hst) & _)]].
  - exact (wclose_ok0_src s m sp file f (or_introl H)).
  - exact (wclose_ok0_src s m sp file f (or_intror H)).
  - intros g E _. exact (proj2 (proj2 (proj2 (proj2 (proj2 (Hst g E)))))).
Qed.

(** gzclose_w(file) (reached through gzclose, for a writing handle). *)
Definition gzclose_w_stmtE : Prop :=
  forall (f : option G) (file : Z),
  gz_room f 0 -> (forall g, f = Some g -> g_mode g = GZ_WRITE) ->
  gzc FGzclose_w f (gzclose_w gops gfuel f) [] fst
    (fun _ s m sp a0 _ _ _ _ _ _ _ => wclose_ok s m file f /\ a0 = wz file /\ wr_okf wr_ok s f
                                      /\ stale_src_ok m sp file f)
    (fun r s' m' a0' => rfile file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None).

End ApiE.

(* ------------------------------------------------------------------------- *)
(* Road (B): the refusal kept across the error tail (TL 15:03Z item 1)       *)
(* ------------------------------------------------------------------------- *)

(** Road (B) for     's refusal (g-residue 15:00Z item 3; TL 15:03Z item 1;        's 14:12Z counterexample: no state
    predicate is kept by EVERY frame, a close and an open in between lift it). The refusal of gz_comp's failed write
    ([GzCalleesE.wr_refused], [GzContractsE.stale_ok]) is carried to gzclose_w's retry only across the calls that sit
    between them, through keep variants of their contracts: the pre adds [wr_all s L], the post [wr_all s' L], for any
    list [L] of (fd, length) refusals ([L = []]: the contract as it was).
    CALLS CHECKED between the refused write and the retry (the receipt the TL asked for):
    - plain (GzP/GzCompE, gz_comp's error tail after a refused write, [gz_comp_okE]): __errno_location
      ([GzReadCallsG.errno_spec]), strerror ([GzReadCallsG.strerror_spec]), gz_error ([GzContracts.gz_error_stmt],
      which itself calls free, strlen, malloc and snprintf; musl's snprintf writes through a string FILE, no fd);
      then gz_comp returns -1; gz_write's failure arm makes no
      call (src_stale, the epilogue); the API (gzputs / gzfwrite / gzputc) only returns; the harness's VLA_CLOSE
      passes the same state (GzH's hypothesis) and the loop exits to the epilogue, whose first call is gzclose;
      gzclose dispatches to gzclose_w with no call; gzclose_w's gz_seek_pending is skipped (a stale handle has seek
      0, [stale_h]) and its gz_comp(Z_FINISH)'s first act is the retry ([gz_comp_okEs]).
    - ASan (GzAW/PGzcompAE): the same tail through [errno_specAG], [strerror_specAGk] and [gz_error_stmtA]
      (GzAW/GzWriteContractsAE's keep variants); gz_write / the APIs / the harness as above.
    None of these closes or opens an fd. *)
Section KeepR.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variables (errno_stack strerror_stack : Z).
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable errno_at : St -> mem -> Z -> Prop.
Variable wr_refused : St -> Z -> Z -> Prop.

Local Notation call := (call_contract segs env frame).

(** Every refusal of the list holds in the state. *)
Definition wr_all (s : St) (L : list (Z * Z)) : Prop := Forall (fun k => wr_refused s (fst k) (snd k)) L.

(** [GzReadCallsG.errno_spec], the refusals kept. *)
Definition errno_spec_r : Prop :=
  forall (L : list (Z * Z)) (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  call GzReadCallsG.GZC_ERRNO errno_stack O (gret gops tt) [] Kx (fun _ => O)
    (fun _ s m _ _ _ _ _ _ _ _ _ => errno_at s m e /\ wr_all s L)
    (fun _ s' m' a0' => (exists P, a0' = wz P /\ rw_cells segs m' P [C4 (wz e)] /\ errno_at s' m' e) /\ wr_all s' L).

(** [GzReadCallsG.strerror_spec], the refusals kept. *)
Definition strerror_spec_r : Prop :=
  forall (L : list (Z * Z)) (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  0 < e < 4096 ->
  call GzReadCallsG.GZC_STRERROR strerror_stack O (gret gops tt) [] Kx (fun _ => O)
    (fun _ s _ _ a0 _ _ _ _ _ _ _ => a0 = wz e /\ wr_all s L)
    (fun _ s' m' a0' => (exists M, a0' = wz M
       /\ cstr segs m' M (gstrerror gops e) /\ ro_bytes segs M (gz_bytes (gstrerror gops e ++ [0]))
       /\ zlen (gstrerror gops e) <= 46
       /\ exists sl, ro_bytes segs (M + zlen (gstrerror gops e) + 1) sl
                     /\ (- (M + zlen (gstrerror gops e) + 1)) mod 8 <= Z.of_nat (length sl)
                     /\ M + zlen (gstrerror gops e) + 1 + Z.of_nat (length sl) <= 2 ^ 64) /\ wr_all s' L).

(** [GzContracts.gz_error_stmt], the refusals kept. *)
Definition gz_error_stmt_r : Prop :=
  forall (L : list (Z * Z)) (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest : list (ptr * Z))
         (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  in_int err -> in_int (g_err g) ->
  0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 ->
  In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr Orest) ->
  msg_ok g ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  let A := addr (g_self g) in
  call (pc_of FGz_error) (stack_of FGz_error)
    ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ Orest) (gz_error gops g err msg) []
    ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest)
    (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
    (fun _ s m _ a0 a1 a2 _ _ _ _ _ =>
       (rw_cells segs m A (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
        /\ cstr segs m (addr (fst (g_path g))) (snd (g_path g))
        /\ a0 = wz A /\ a1 = gzw err
        /\ match msg with
           | None => a2 = wz 0
           | Some bs => cstr segs m M bs /\ ro_bytes segs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ a2 = wz M
                        /\ (err <> Z_MEM_ERROR ->
                             exists sl, ro_bytes segs (M + zlen bs + 1) sl
                                        /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                                        /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
           end) /\ wr_all s L)
    (fun g' s' m' _ =>
       (err_result g err g' /\ msg_ok g'
        /\ rw_cells segs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
        /\ forall p bs, g_msg g' = Some (p, bs) ->
             u8arr segs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
             /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                       ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest)) /\ wr_all s' L).

(** A stronger precondition: the same call meets a contract that asks more. *)
Lemma call_contract_pre : forall {A : Type} pc stk O (act : @M St A) X K O'
    (pre pre' : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop) R,
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre' c s m sp a0 a1 a2 a3 a4 a5 a6 a7 -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  call pc stk O act X K O' pre R -> call pc stk O act X K O' pre' R.
Proof.
  intros A pc stk O act X K O' pre pre' R Hp H. unfold call_contract in *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre.
  exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv (Hp _ _ _ _ _ _ _ _ _ _ _ _ Hpre)).
Qed.

(** The refusal a stale handle carries ([GzContractsE.stale_ok]), as a one-row list: what gz_comp's error tail keeps. *)
Definition stale_keys (g : G) : list (Z * Z) :=
  [(g_fd g, if g_direct g =? 0 then Z.min (s_nout (g_strm g) - x_next (g_x g)) GZ_MAXPUT
            else Z.min (s_ain (g_strm g)) GZ_MAXPUT)].

Lemma stale_ok_keys : forall s (g : G), stale_ok wr_refused s g -> wr_all s (stale_keys g).
Proof.
  intros s g [Hd Hn]. unfold wr_all, stale_keys. constructor; [| constructor]. cbn [fst snd].
  destruct (Z.eqb_spec (g_direct g) 0) as [E|E].
  - exact (proj1 (proj2 (proj2 (Hd E)))).
  - exact (Hn E).
Qed.

(** [stale_ok]'s other facts are about the handle alone: the refusal, kept, gives it back in the later state. *)
Lemma stale_ok_keys_back : forall s s' (g : G),
  stale_ok wr_refused s g -> wr_all s' (stale_keys g) -> stale_ok wr_refused s' g.
Proof.
  intros s s' g [Hd Hn] Hw. unfold wr_all, stale_keys in Hw. apply Forall_inv in Hw. cbn [fst snd] in Hw. split.
  - intros E. destruct (Hd E) as (A & B & _ & D). rewrite (proj2 (Z.eqb_eq _ _) E) in Hw.
    split; [exact A| split; [exact B| split; [exact Hw| exact D]]].
  - intros E. rewrite (proj2 (Z.eqb_neq _ _) E) in Hw. exact Hw.
Qed.

(** With no refusal to keep ([L = []]) each keep variant is its base contract. *)
Lemma errno_spec_r_base : errno_spec_r -> GzReadCallsG.errno_spec segs gops errno_stack env frame errno_at.
Proof.
  intros H O Kx e. eapply call_contract_mono; [| eapply call_contract_pre; [| exact (H [] O Kx e)]].
  - intros r s' m' a0' Hr. exact (proj1 Hr).
  - intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 Hp. split; [exact Hp| constructor].
Qed.

Lemma strerror_spec_r_base : strerror_spec_r -> GzReadCallsG.strerror_spec segs gops strerror_stack env frame.
Proof.
  intros H O Kx e He. eapply call_contract_mono; [| eapply call_contract_pre; [| exact (H [] O Kx e He)]].
  - intros r s' m' a0' Hr. exact (proj1 Hr).
  - intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 Hp. split; [exact Hp| constructor].
Qed.

Lemma gz_error_stmt_r_base : gz_error_stmt_r -> gz_error_stmt segs gops pc_of stack_of addr env frame.
Proof.
  intros H g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9 A.
  eapply call_contract_mono; [| eapply call_contract_pre;
    [| exact (H [] g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 H1 H2 H3 H4 H5 H6 H7 H8 H9)]].
  - intros r s' m' a0' Hr. exact (proj1 Hr).
  - intros c s m sp a0 a1 a2 a3 a4 a5 a6 a7 Hp. split; [exact Hp| constructor].
Qed.

End KeepR.
