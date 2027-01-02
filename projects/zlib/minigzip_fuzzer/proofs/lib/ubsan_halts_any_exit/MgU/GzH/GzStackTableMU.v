(** * MgU.GzH.GzStackTableMU — a stack table for minigzip's UBSan image MU (       , H-ubsan U5 (a) (ii), 2026-11-04;
      a PROPOSAL, see         04:29Z)

    GzH/GzStackTable's [gzio_stack_of gr_csMg gr_xs] (what U6's fields charge today), with the rows that the MU read
    side deepens raised:
    - gz_avail +32: gz_load is a function of its own at MU (gz_avail 32 + gz_load 48 above read / errno / strerror /
      gz_error; plain gz_avail is one 48-byte frame);
    - gz_read +16: gz_skip is a function of its own at MU (gz_read 80 + gz_skip 32 above gz_fetch; plain is 96);
    - gzread, gzfread, gzgetc, gzgetc_ +16: they call gz_read;
    - r2 (               05:08Z, from the MU write walks' 34 stack hypotheses): gz_init +16 (MU's gz_init has a 32-byte
      frame where plain's has 16; gz_comp's own gz_init row is then exactly at its bound).
    - r3 (               05:28Z item 3, TL 05:32Z item 3): MU's own callee table [gr_csMU], which is [gr_csMg] with
      deflateReset at 192 (U2's GzUW/UW_DReset [Z_DRESET_STACKU]: MU's deflateReset is deeper than plain's, where
      [gr_csMg] gives 64), and the table is now computed from it.  deflateReset is called only by gz_comp, whose budget
      is gz_init's (96 + 8464 = 8560 >= 96 + 192), so every row keeps its value ([gzio_stack_of_mu_base]).  The MU
      deflate callees' other budget premises hold at [gr_csMU] too (MgU/GzH/GzStackTableMUD).
    - zlib 1.4 (      , 2026-11-13), the read side: gz_avail +48 (was +32): 1.4's gz_load has a 64-byte frame (gz_avail
      32 + gz_load 64 above read / strerror / gz_error; 1.3.1: 32 + 48); gz_look +16: it calls gz_avail, and 32 + MU's
      gz_avail row is above the plain gz_look row (MgU/GzInst/GzOblMgRdT's [mu_look_row_needed]); gzdirect +16: it
      calls gz_look.
    - zlib 1.4, the write side: gz_comp +16: the plain 1.4 gz_comp has an 80-byte frame (1.3.1: 96), so its row is
      80 + the plain gz_init row, and MU's gz_init row is 16 above that (r2); at 1.3.1 the plain frame's 16 spare bytes
      covered it ("exactly at its bound"), at 1.4 they are gone (pu4-s58: GzOblMgEUT's budget check failed).  With it
      +16 for what stands on gz_comp: gz_zero, gz_write, gzclose_w, gzclose (the MU write walks' budgets), and gzfwrite,
      gzputc, gzputs, gzflush, gzsetparams, gzvprintf, gzprintf (no MU walk; they call gz_zero / gz_write / gz_comp).
    Every other row is the plain one (MgU/GzInst/GzOblMgRdT checks the MU read walks' budgets at it by computation;
    what the MU write walks ask of the write rows is theirs to check).  NEW. *)

From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS GzOblMg.
Open Scope Z_scope.

(** MU's callee budgets: minigzip's ([gr_csMg]: GzModelsRS's leaves, COpen at    's wrapper) with deflateReset at MU's
    depth. *)
Definition gr_csMU (c : gz_callee) : Z := match c with CDeflateReset => 192 | _ => gr_csMg c end.

Definition gzio_stack_of_mu (f : gz_fn) : Z :=
  match f with
  | FGz_avail => gzio_stack_of gr_csMU gr_xs FGz_avail + 48
  | FGz_look => gzio_stack_of gr_csMU gr_xs FGz_look + 16
  | FGzdirect => gzio_stack_of gr_csMU gr_xs FGzdirect + 16
  | FGz_comp => gzio_stack_of gr_csMU gr_xs FGz_comp + 16
  | FGz_zero => gzio_stack_of gr_csMU gr_xs FGz_zero + 16
  | FGz_write => gzio_stack_of gr_csMU gr_xs FGz_write + 16
  | FGzclose_w => gzio_stack_of gr_csMU gr_xs FGzclose_w + 16
  | FGzclose => gzio_stack_of gr_csMU gr_xs FGzclose + 16
  | FGzfwrite => gzio_stack_of gr_csMU gr_xs FGzfwrite + 16
  | FGzputc => gzio_stack_of gr_csMU gr_xs FGzputc + 16
  | FGzputs => gzio_stack_of gr_csMU gr_xs FGzputs + 16
  | FGzflush => gzio_stack_of gr_csMU gr_xs FGzflush + 16
  | FGzsetparams => gzio_stack_of gr_csMU gr_xs FGzsetparams + 16
  | FGzvprintf => gzio_stack_of gr_csMU gr_xs FGzvprintf + 16
  | FGzprintf => gzio_stack_of gr_csMU gr_xs FGzprintf + 16
  | FGz_read => gzio_stack_of gr_csMU gr_xs FGz_read + 16
  | FGzread => gzio_stack_of gr_csMU gr_xs FGzread + 16
  | FGzfread => gzio_stack_of gr_csMU gr_xs FGzfread + 16
  | FGzgetc => gzio_stack_of gr_csMU gr_xs FGzgetc + 16
  | FGzgetc_ => gzio_stack_of gr_csMU gr_xs FGzgetc_ + 16
  | FGz_init => gzio_stack_of gr_csMU gr_xs FGz_init + 16
  | _ => gzio_stack_of gr_csMU gr_xs f
  end.

(** The raised deflateReset row moves no budget of the table. *)
Lemma gzio_stack_of_mu_base : forall f, gzio_stack_of gr_csMU gr_xs f = gzio_stack_of gr_csMg gr_xs f.
Proof. destruct f; vm_compute; reflexivity. Qed.
