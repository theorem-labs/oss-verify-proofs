(** * MgTG.TdGzWrite —         (minigzip (b), 2026-11-03, TL 12:07Z item 2): the write side's TD facts at
      minigzip's instance, at        's [MgT.TdW.tdoW] (DRAFT: gz_comp's write-out loop so far)

    - [wgapb_wfile]: a write fd at the end of its file ([MgWFile.wfile]) meets lps's node safety for a write;
    - [td_wloop]: gz_comp's write-out loop ([gz_wloop]) from a [wfile] state: defined with fuel above the bytes it
      still writes (each write is answered with every byte: [write_resW_wfile]). NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import ReadWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile MReadG MHandle MApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWFile MgWLoop MgGzLemmas MgS5Sess MgWSess MgWWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzKit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** A write fd at the end of its file: lps's node safety for any write through it. *)
Lemma wgapb_wfile : forall s fd p file bs, wfile s fd p file -> wgapb s fd bs = true.
Proof.
  intros s fd p file bs (Gf & Fp & Hf). unfold wgapb. rewrite Gf, Fp.
  unfold modeled_file_gap. destruct bs; [reflexivity|]. unfold modeled_zero_fill.
  apply Z.leb_le. rewrite unsigned_lit by (unfold zlen in *; lia). rewrite gz_bytes_length.
  unfold zlen in *. unfold rw_bytes_max. lia.
Qed.

Section WLoopTD.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).

(** One write through a write fd at the end of its file: every byte, the ghost's write, [GR] kept. *)
Lemma td_c_write : forall X (s0 : GSt) (fd : Z) (p : Fs.ino) (file bs : list Z),
  wfile s0 fd p file -> fd_rangeb fd = true -> bs <> [] -> zlen file + zlen bs < 2 ^ 62 ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (c_write gops fd bs)
        (fun r s' mo => GR X s' mo /\ r = inl (zlen bs) /\ s' = write_ghost fd (gz_bytes bs) s0).
Proof.
  intros X s0 fd p file bs Hw Hfd Hb Hl.
  destruct (write_resW_wfile s0 fd p file bs Hw Hb Hl) as [EW _].
  assert (Hz : 1 <= zlen bs) by (destruct bs; [contradiction| unfold zlen; cbn [length]; lia]).
  (* zlib 1.4 line (NWriteR): a write-only fd is never refused (as Mg3/MgWLoop.c_write_w) *)
  assert (WN : wref_ghostW s0 fd (zlen bs) = None)
    by (destruct (wfile_wfile_w s0 fd p file Hw) as (off & data & Gw & _); unfold wref_ghostW; rewrite Gw;
        reflexivity).
  unfold c_write. cbn [gsys_write gzopsMg gbind gret].
  eapply mspec_bind.
  { apply (g_sys_writeW_spec X fd bs s0 (zlen bs) (write_ghost fd (gz_bytes bs) s0) Hfd Hz).
    - change (bytes_of bs) with (gz_bytes bs). exact EW.
    - change (bytes_of bs) with (gz_bytes bs). exact (wgapb_wfile s0 fd p file (gz_bytes bs) Hw).
    - exact WN. }
  intros v. apply mspec_ret. intros s mo (HG & -> & ->). split; [exact HG|]. split; [| reflexivity].
  unfold sys_failed. replace (-4095 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia).
  replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(** gz_comp's write-out loop, defined from a write fd at the end of its file, fuel above what it still writes. *)
Lemma td_wloop : forall (n : nat) (g : G) (p : Fs.ino) (file : list Z) (O : list bptr) (s0 : GSt),
  wfile s0 (g_fd g) p file -> fd_rangeb (g_fd g) = true ->
  0 <= x_next (g_x g) <= s_nout (g_strm g) -> s_nout (g_strm g) <= zlen (b_data (g_out g)) ->
  zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
  s_nout (g_strm g) - x_next (g_x g) < Z.of_nat n ->
  tdoW O (fun s => s = s0) (gz_wloop gops n g) (fun _ => O) (fun _ _ => True).
Proof.
  induction n as [|n IH]; intros g p file O s0 Hw Hfd Hx Hn Hl Hfu.
  { cbn [Z.of_nat] in Hfu. lia. }
  intros X. cbn [gz_wloop]. cbv zeta.
  destruct (x_next (g_x g) <? s_nout (g_strm g)) eqn:Elt.
  - apply Z.ltb_lt in Elt.
    set (put := Z.min (s_nout (g_strm g) - x_next (g_x g)) GZ_MAXPUT).
    assert (Hput : 1 <= put <= s_nout (g_strm g) - x_next (g_x g)) by (unfold put, GZ_MAXPUT; lia).
    set (bs := lsub (b_data (g_out g)) (x_next (g_x g)) put).
    assert (Hbs : zlen bs = put) by (unfold bs; apply lsub_len; lia).
    assert (Hne : bs <> []).
    { intros E. rewrite E in Hbs. unfold zlen in Hbs. cbn in Hbs. clearbody put. clear -Hbs Hput. lia. }
    assert (Hl1 : zlen file + zlen bs < 2 ^ 62) by (rewrite Hbs; clearbody put; clear -Hl Hput; lia).
    cbn [gbind gzopsMg].
    eapply mspec_bind; [exact (td_c_write (O ++ X) s0 (g_fd g) p file bs Hw Hfd Hne Hl1)|].
    intros r. apply mspec_pointwise. intros s mo (HG & -> & ->). cbv iota. rewrite Hbs.
    destruct (write_resW_wfile s0 (g_fd g) p file bs Hw Hne Hl1) as [_ Hw1].
    (* zlib 1.4 (s2): the loop goes on from [set_again 0 g] *)
    eapply mspec_pre; [apply (IH (set_xnext (x_next (g_x g) + put) (set_again 0 g)) p (file ++ bs) O
                                  (write_ghost (g_fd g) (gz_bytes bs) s0))|].
    + exact Hw1.
    + exact Hfd.
    + cbn [g_x x_next set_xnext set_x g_strm set_again]. clearbody put. lia.
    + exact Hn.
    + cbn [g_x x_next set_xnext set_x g_strm set_again]. rewrite zlen_app', Hbs. clearbody put. lia.
    + cbn [g_x x_next set_xnext set_x g_strm set_again]. rewrite Nat2Z.inj_succ in Hfu. clearbody put. lia.
    + intros s' mo' [-> ->]. split; [reflexivity| exact HG].
  - cbn [gret gzopsMg]. apply mspec_ret. intros s mo [_ HG]. split; [exact I| exact HG].
Qed.

End WLoopTD.

(* ------------------------------------------------------------------------- *)
(* gz_comp's deflate loop: its termination from a bound on the session's output *)
(* ------------------------------------------------------------------------- *)

Section DLoopTD.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(* #2049 (       m8): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.
Variable x0 : deflate_state.
(** [x0] is a deflateInit2 state (Mg3.MgWWrite's [X0], which its [comp_nf] takes). *)
Hypothesis X0 : exists (Gj : N -> Z -> Z) (lv st : Z),
  0 <= lv <= 9 /\ 0 <= st <= GzDefs.Z_FIXED /\ x0 = DInit2c.dinitG2_of Gj cs0 lv st.
(** The output bound asked of              / unit-d (                             item 3): an S5 session from [x0],
    all Z_NO_FLUSH calls with room, fed at most MG_MAXSIZE bytes, has written at most [B] bytes. *)
Variable B : Z.
Hypothesis HB : B < 2 ^ 61.
Hypothesis DOUT : forall (ops : list s5op) (x : deflate_state) (u codes outs : list Z),
  s5_run x0 [] ops = (x, u, codes, outs) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ op_flush o = Z_NO_FLUSH) ops ->
  zlen (s5_fed ops) <= MG_MAXSIZE -> zlen outs <= B.

(** A session within the fed bound: its file and pending output are below [B]. *)
Lemma wsess_bound : forall (g : gzst gptr GDS GISR) (s : GSt) (fed : list Z),
  wsess p x0 g s fed -> zlen fed <= MG_MAXSIZE ->
  exists file, wfile s (g_fd g) p file /\ zlen file + zlen (out_pend g) <= B.
Proof.
  intros g s fed Hs Hf.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  assert (Hfo : zlen (s5_fed ops) <= MG_MAXSIZE)
    by (rewrite Efed, zlen_app' in Hf; assert (0 <= zlen added) by (unfold zlen; lia); lia).
  pose proof (DOUT ops (dd_x d) u codes outs Erun Hops Hfo) as Hb.
  destruct (Hfile ltac:(lia)) as (file & Eo & Hwf).
  exists file. split; [exact Hwf|]. rewrite Eo, zlen_app' in Hb. exact Hb.
Qed.

(** Two files a write fd is at the end of have one length. *)
Lemma wfile_len : forall s fd q file file', wfile s fd q file -> wfile s fd q file' -> zlen file = zlen file'.
Proof.
  intros s fd q file file' (G1 & _ & H1) (G2 & _ & H2).
  assert (E : wz (zlen file) = wz (zlen file')) by congruence.
  apply (f_equal (@bv_unsigned 64)) in E. rewrite !unsigned_lit in E by (unfold zlen in *; lia). exact E.
Qed.

Lemma if01_bounds : forall b : bool, 0 <= (if b then 0 else 1) <= 1.
Proof. intros []; lia. Qed.

(** A pure precondition, pointwise. *)
Lemma tdoW_pointwise : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall s1, Inv s1 -> tdoW O (fun s => s = s1) m O' P) -> tdoW O Inv m O' P.
Proof. intros A O Inv m O' P H X s mo [HI HO]. exact (H s HI X s mo (conj eq_refl HO)). Qed.

Variable gfuel : nat.
(**        's fuel premise (                             item 1). *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).

(** One deflate call keeps the handle's blocks (the stream's are its pointers'). *)
Lemma hb_after : forall (g : G) (d : GDS) (r : deflate_state * Z), s_z (g_strm g) = ZDef d -> hb (g_after g d r) = hb g.
Proof.
  intros g d r E. rewrite !hblk_eq.
  change (s_z (g_strm (g_after g d r))) with (@ZDef GDS GISR (set_dx d (fst r))).
  rewrite E. reflexivity.
Qed.

(** gz_comp's deflate loop at Z_NO_FLUSH, defined: fuel above what the session may still write ([B] less the file
    and the pending output).  A write-out keeps that sum; a call that continues the loop adds at least one byte.
    The handle's blocks are kept. *)
Lemma td_dloop_nf : forall (n : nat) (g : G) (s0 : GSt) (fed : list Z) (prev : Z) (O : list bptr),
  wsess p x0 g s0 fed -> zlen fed <= MG_MAXSIZE ->
  (forall file, wfile s0 (g_fd g) p file -> B - (zlen file + zlen (out_pend g)) < Z.of_nat n) ->
  tdoW O (fun s => s = s0) (gz_dloop gops gfuel n g Z_NO_FLUSH prev) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  induction n as [|n IH]; intros g s0 fed prev O Hs Hf Hfu.
  { destruct (wsess_bound g s0 fed Hs Hf) as (file & Hwf & Hb). specialize (Hfu file Hwf).
    cbn [Z.of_nat] in Hfu. lia. }
  (* the deflate call and what follows, from the state after the write-out *)
  assert (STEP : forall (g2 : G) (s2 : GSt), wsess p x0 g2 s2 fed -> 0 < s_aout (g_strm g2) ->
    (forall file, wfile s2 (g_fd g2) p file -> B - (zlen file + zlen (out_pend g2)) < Z.of_nat (S n)) ->
    hb g2 = hb g ->
    tdoW O (fun s => s = s2)
      (match s_z (g_strm g2) with
       | ZDef d =>
           in_read gops g2 (fun inb =>
           let have := s_aout (g_strm g2) in
           let '(d', used, outb, rc) := gd_deflate gops d inb have Z_NO_FLUSH in
           let g3 := out_put outb (in_advance used (set_z (ZDef d') g2)) in
           if rc =? Z_STREAM_ERROR
           then gbind gops (gz_error gops g3 Z_STREAM_ERROR (Some msg_deflate_corrupt)) (fun g' => gret gops (g', -1))
           else if have - s_aout (g_strm g3) =? 0 then gret gops (g3, 0) else gz_dloop gops gfuel n g3 Z_NO_FLUSH rc)
       | _ => gunr gops
       end) (fun _ => O) (fun r _ => hb (fst r) = hb g)).
  { intros g2 s2 Hs2 Hpos Hfu2 Hk2.
    pose proof Hs2 as (d & _ & _ & _ & _ & _ & Ez & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
    (* zlib 1.4 line of the model (s2): deflate's input is read through [in_read]; this handle's source is long *)
    pose proof (hshape_long g2 Hsh2) as Hlong2.
    destruct Hsh2 as (_ & Hol2 & Hx2 & Hna2 & _).
    rewrite Ez. cbv beta iota. rewrite in_read_long by exact Hlong2. cbv beta zeta.
    change (gd_deflate gops d) with (gd_deflate_of d). rewrite gd_deflate_s5.
    remember (s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_NO_FLUSH) as r eqn:Er.
    cbv beta iota.
    change (out_put (s5_out (fst r)) (in_advance (s5_used (fst r)) (set_z (ZDef (set_dx d (fst r))) g2)))
      with (g_after g2 d r).
    destruct (dcall_nf p x0 g2 s2 fed d r Hs2 Ez Hpos Er) as (Hrc & Hs3 & Ha3 & _).
    replace (snd r =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact Hrc).
    rewrite Ha3. replace (s_aout (g_strm g2) - (s_aout (g_strm g2) - zlen (s5_out (fst r))))
      with (zlen (s5_out (fst r))) by lia.
    destruct (zlen (s5_out (fst r)) =? 0) eqn:E0.
    - cbn [gret gzopsMg]. apply tdoW_ret. intros _ _. cbn [fst]. rewrite (hb_after g2 d r Ez). exact Hk2.
    - apply Z.eqb_neq in E0.
      pose proof Hs3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsh3 & _).
      destruct Hsh3 as (_ & _ & _ & _ & Ha03 & _). rewrite Ha3 in Ha03.
      assert (Hz0 : 0 <= zlen (s5_out (fst r))) by (unfold zlen; lia).
      assert (Hfu3 : forall file, wfile s2 (g_fd (g_after g2 d r)) p file ->
                       B - (zlen file + zlen (out_pend (g_after g2 d r))) < Z.of_nat n).
      { intros file Hwf. rewrite ga_fd in Hwf. specialize (Hfu2 file Hwf).
        rewrite (ga_pend g2 d r Hx2 ltac:(lia)), zlen_app'. rewrite Nat2Z.inj_succ in Hfu2. lia. }
      eapply tdoW_conseq; [| exact (IH (g_after g2 d r) s2 fed (snd r) O Hs3 Hf Hfu3) |];
        [intros s' Hs'; exact Hs' | intros a s' Ha; cbv beta in Ha |- *; rewrite Ha, (hb_after g2 d r Ez); exact Hk2]. }
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                    & Hfile).
  pose proof Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
  (* #2049 (       m8): the fd's file and its room below 2^62 (wloop_ok's new premises), from [wsess_bound] *)
  destruct (wsess_bound g s0 fed Hs Hf) as (file0 & Hwf0 & Hbd0).
  assert (Hb0 : zlen file0 + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62).
  { assert (Hp0 : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
    rewrite <- Hp0. lia. }
  (* zlib 1.4 (s2): gz_wloop's handle is [g] with some [again] (MgWLoop.wl_g) *)
  pose proof (wloop_ok vsnprintf gfuel g p s0 file0 Hwf0 Hfd Hx ltac:(lia) Hb0) as WL.
  destruct (wl_g_eq g) as [ag Eag]. rewrite Eag in WL. clear Eag.
  cbn [gz_dloop]. rewrite Z.eqb_refl. cbn [negb andb]. rewrite orb_false_r.
  destruct (s_aout (g_strm g) =? 0) eqn:Ea.
  - (* out is full: write it out first, then reset it *)
    apply Z.eqb_eq in Ea.
    destruct (wsess_bound g s0 fed Hs Hf) as (file & Hwf & Hb).
    assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
    set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size (set_xnext (s_nout (g_strm g)) (set_again ag g)))
                                                (set_xnext (s_nout (g_strm g)) (set_again ag g))))).
    eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O)
      (Q := fun r s => r = (g2, 0) /\ wfile_w s (g_fd g) p
            /\ forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                 wfile s (g_fd g) p (file ++ out_pend g)).
    { eapply tdoW_bind.
      { exact (tdoW_sall O _ _ _ _ _
                 (td_wloop vsnprintf gfuel g p file O s0 Hwf Hfd Hx ltac:(lia) ltac:(lia) ltac:(lia))
                 WL). }
      intros [g1 r1]. apply tdoW_pointwise. intros s1 (_ & E1 & E2 & Hw1 & Hf1). cbn [fst snd] in E1, E2.
      subst r1 g1. cbv beta iota.
      replace (0 =? -1) with false by reflexivity.
      replace (s_aout (g_strm (set_xnext (s_nout (g_strm g)) (set_again ag g))) =? 0) with true
        by (symmetry; apply Z.eqb_eq; exact Ea).
      cbv iota. cbn [gret gzopsMg]. apply tdoW_ret. intros s ->.
      split; [reflexivity|]. split; [exact Hw1| exact Hf1]. }
    intros [g2' r2]. apply tdoW_pointwise. intros s (E2 & Hw1 & Hf1). injection E2 as -> ->.
    cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    apply (STEP g2 s); [| unfold g2; cbn; lia | | unfold g2; rewrite !hblk_eq; reflexivity].
    + exists d, ops, u, codes, outs, added.
      split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
      split; [exact Efed|]. split; [exact Eav|]. split; [exact Hby|].
      split.
      { unfold hshape. unfold g2. cbn [g_size g_out g_x x_next g_strm s_nout s_aout g_fd s_ain set_xnext set_nout set_aout
          set_x GzDefs.set_strm set_again].
        change (in_avail (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
          with (in_avail g).
        change (src_off (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
          with (src_off g).
        split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
        split; [exact Hain|]. split; [exact Hain31| exact Hoff]. }
      split; [exact Hw1|].
      intros Hlt. destruct (Hfile Hlt) as (file1 & Eo & Hwf1).
      exists (file1 ++ out_pend g). split.
      * rewrite Eo. unfold g2, out_pend at 2. cbn. rewrite app_nil_r. reflexivity.
      * apply Hf1; [exact Hwf1|].
        rewrite Eo in Hlt. unfold zlen in Hlt, Hp |- *. rewrite length_app in Hlt. lia.
    + intros file' Hwf'.
      assert (Ep2 : out_pend g2 = []) by (unfold g2, out_pend; cbn; reflexivity).
      rewrite Ep2. change (zlen (@nil Z)) with 0.
      pose proof (Hf1 file Hwf ltac:(lia)) as Hwf2.
      rewrite (wfile_len s (g_fd g) p file' (file ++ out_pend g) Hwf' Hwf2), zlen_app'.
      specialize (Hfu file Hwf). lia.
  - (* room in out: deflate now *)
    apply Z.eqb_neq in Ea.
    eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
    { cbv iota. cbn [gret gzopsMg]. apply tdoW_ret. intros s ->. split; reflexivity. }
    intros [g' r']. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->.
    cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    exact (STEP g s0 Hs ltac:(lia) Hfu eq_refl).
Qed.

(** gz_comp at Z_NO_FLUSH on a session within the fed bound: defined, the handle's blocks kept. *)
Lemma td_comp_nf : forall (g : G) (s0 : GSt) (fed : list Z) (O : list bptr),
  wsess p x0 g s0 fed -> wmode g -> zlen fed <= MG_MAXSIZE ->
  tdoW O (fun s => s = s0) (gz_comp gops gfuel g Z_NO_FLUSH) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  intros g s0 fed O Hs (Hm & He & Hd & Hr & Hk) Hf.
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & _ & _ & _ & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _).
  unfold gz_comp. cbn [gbind gret gzopsMg].
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g0 r0]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. rewrite Hd. cbv iota. cbn [negb Z.eqb].
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, false) /\ s = s0).
  { rewrite Hr. cbn [negb Z.eqb]. apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g1 st]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  eapply tdoW_bind.
  { apply (td_dloop_nf gfuel g s0 fed Z_OK O Hs Hf).
    intros file _. assert (0 <= zlen file) by (unfold zlen; lia).
    assert (0 <= zlen (out_pend g)) by (unfold zlen; lia). lia. }
  intros [g2 r2]. cbv beta iota. destruct (r2 =? -1); apply tdoW_ret; intros s' H; exact H.
Qed.

(** gz_write's large branch: one gz_comp on the caller's buffer. *)
Lemma td_wdir : forall (n : nat) (g : G) (s0 : GSt) (fed buf : list Z) (O : list bptr),
  (0 < n)%nat -> wsess p x0 g s0 fed -> in_avail g = [] -> wmode g -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen fed + zlen buf <= MG_MAXSIZE ->
  tdoW O (fun s => s = s0) (gz_wdir_loop gops gfuel n (set_src (SrcUser buf 0) g) (zlen buf)) (fun _ => O)
    (fun r _ => hb (fst r) = hb g).
Proof.
  (* zlib 1.4 (s2, 2026-11-12), as Mg3/MgWWrite.wdir_ok: the position is advanced after gz_comp by what it
     consumed; gz_comp consumed everything (its SALL fact), so the loop returns after one round *)
  intros [|n] g s0 fed buf O Hn Hs E0 Hm Hb Hl Hf; [lia|]. cbn [gz_wdir_loop].
  replace (Z.min (zlen buf) UINT_MAX) with (zlen buf) by (unfold UINT_MAX; lia).
  cbv zeta. cbn [gbind gret gzopsMg].
  set (g1 := set_ain (zlen buf) (set_src (SrcUser buf 0) g)).
  assert (Hs1 : wsess p x0 g1 s0 (fed ++ buf))
    by exact (wsess_user p x0 g s0 fed buf (x_pos (g_x g)) Hs E0 Hb ltac:(lia)).
  assert (Hm1 : wmode g1) by exact Hm.
  assert (Hk1 : hb g1 = hb g) by (unfold g1; rewrite !hblk_eq; reflexivity).
  eapply tdoW_bind.
  { exact (tdoW_sall O _ _ _ _ _ (td_comp_nf g1 s0 (fed ++ buf) O Hs1 Hm1 ltac:(rewrite zlen_app'; lia))
             (comp_nf vsnprintf gfuel p x0 X0 g1 s0 (fed ++ buf) ltac:(rewrite zlen_app'; unfold MG_MAXSIZE in *; lia) Hs1 Hm1)). }
  intros [g2 r2]. apply tdoW_pointwise. intros s (Hk2 & E1 & E2 & E3 & E4 & E5).
  cbn [fst snd] in Hk2, E1, E2, E3, E4, E5. subst r2. cbv beta iota.
  pose proof E2 as (d2 & ops2 & u2 & codes2 & outs2 & added2 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
  assert (Ea2 : s_ain (g_strm g2) = 0).
  { destruct Hsh2 as (_ & _ & _ & _ & _ & _ & Hain2 & _). rewrite E3 in Hain2. symmetry. exact Hain2. }
  rewrite Ea2. replace (0 =? -1) with false by reflexivity. cbv iota.
  rewrite Z.sub_0_r, Z.sub_diag. cbn [Z.eqb]. cbv iota.
  apply tdoW_ret. intros s' _. cbn [fst].
  transitivity (hb g2); [rewrite !hblk_eq; reflexivity|]. rewrite Hk2. exact Hk1.
Qed.

(** gz_write's small branch: each round copies at least one byte, except a first round with [in]'s room used up. *)
Lemma td_wbuf : forall (n : nat) (g : G) (s0 : GSt) (fed buf : list Z) (O : list bptr),
  wsess p x0 g s0 fed -> wmode g -> ishape g -> wsrc g -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 ->
  zlen fed + zlen buf <= MG_MAXSIZE ->
  (if s_ain (g_strm g) =? 0 then 0 else 1) + zlen buf < Z.of_nat n ->
  tdoW O (fun s => s = s0) (gz_wbuf_loop gops gfuel n g buf (zlen buf)) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  induction n as [|n IH]; intros g s0 fed buf O Hs Hm Hi Hw Hb Hl Hf Hfu.
  { cbn [Z.of_nat] in Hfu. pose proof (if01_bounds (s_ain (g_strm g) =? 0)). lia. }
  cbn [gz_wbuf_loop]. cbv zeta.
  (* the handle the copy starts from: input in [in], at [o1] *)
  assert (G1 : exists o1, s_src (g_strm (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)) = SrcIn o1
               /\ wsess p x0 (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) s0 fed
               /\ ishape (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)
               /\ wmode (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)
               /\ (s_ain (g_strm g) = 0 ->
                   o1 = 0 /\ s_ain (g_strm (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g)) = 0)).
  { (*        's MgWWrite.wbuf_ok G1, with the room fact *)
    destruct (s_ain (g_strm g) =? 0) eqn:Ea.
    - apply Z.eqb_eq in Ea. exists 0. split; [reflexivity|].
      destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hwf
                      & Hfile).
      destruct Hsh as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
      assert (E0 : in_avail g = []).
      { rewrite Ea in H7. destruct (in_avail g); [reflexivity| unfold zlen in H7; cbn in H7; lia]. }
      split; [| split].
      + exists d, ops, u, codes, outs, added.
        split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
        split; [exact Efed|]. split; [unfold in_avail; cbn; rewrite Ea; rewrite <- Eav, E0; reflexivity|].
        split; [exact Hby|]. split; [| split; [exact Hwf| exact Hfile]].
        unfold hshape. cbn.
        split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
        split; [exact H6|]. split; [unfold in_avail; cbn; rewrite Ea; reflexivity|].
        split; [exact H8| unfold src_off; cbn; lia].
      + destruct Hi as (I1 & I2 & I3). split; [exact I1|]. split; [exact I2|]. intros off E. cbn in E.
        injection E as <-. cbn. rewrite Ea. lia.
      + split; [exact Hm|]. intros _. split; [reflexivity| exact Ea].
    - apply Z.eqb_neq in Ea. destruct (Hw Ea) as [o1 Eo]. exists o1. split; [exact Eo|].
      split; [exact Hs|]. split; [exact Hi|]. split; [exact Hm|]. intros E. exfalso. exact (Ea E). }
  destruct G1 as (o1 & Eo1 & Hs1 & Hi1 & Hm1 & H01).
  assert (Hk1 : hb (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) = hb g)
    by (destruct (s_ain (g_strm g) =? 0); rewrite !hblk_eq; reflexivity).
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) in *. clearbody g1.
  assert (Eoff : in_off g1 = o1) by (unfold in_off; rewrite Eo1; reflexivity).
  rewrite Eoff.
  pose proof Hi1 as (_ & _ & Hio). specialize (Hio o1 Eo1).
  pose proof Hs1 as (d1 & ops1 & u1 & codes1 & outs1 & added1 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh1 & _).
  pose proof Hsh1 as ((Hsz0 & Hsz1) & _ & _ & _ & _ & _ & _ & (Ha0 & Ha1) & _).
  set (copy := Z.min (g_size g1 - (o1 + s_ain (g_strm g1))) (zlen buf)).
  assert (Hcp : 0 <= copy <= zlen buf) by (unfold copy; lia).
  assert (Hprog : s_ain (g_strm g) = 0 -> 1 <= copy).
  { intros E. destruct (H01 E) as [Eo E1]. unfold copy. rewrite Eo, E1. lia. }
  assert (Hchl : zlen (lsub buf 0 copy) = copy) by (apply lsub_len; lia).
  assert (Hchb : bytes_ok (lsub buf 0 copy)) by (apply lsub_bytes; exact Hb).
  pose proof (wsess_feed_in p x0 g1 s0 fed (lsub buf 0 copy) o1 (x_pos (g_x g1) + copy) Hs1 Eo1 Hi1 Hchb
                ltac:(rewrite Hchl; unfold copy; lia)) as F.
  cbv zeta in F. rewrite Hchl in F. destruct F as (Hs2 & Hi2 & Eo2).
  set (g2 := set_pos (x_pos (g_x g1) + copy)
               (set_ain (s_ain (g_strm g1) + copy)
                  (set_inb (lput (b_data (g_in g1)) (o1 + s_ain (g_strm g1)) (lsub buf 0 copy)) g1))) in *.
  assert (Hm2 : wmode g2) by exact Hm1.
  assert (Hk2 : hb g2 = hb g) by (rewrite <- Hk1; unfold g2; rewrite !hblk_eq; reflexivity).
  cbn [gbind gret gzopsMg].
  destruct (zlen buf - copy =? 0) eqn:El.
  - (* zlib 1.4 (s2): everything is copied: the loop returns at once *)
    cbv iota. apply tdoW_ret. intros s' _. exact Hk2.
  - apply Z.eqb_neq in El. cbv iota.
    assert (Hf2 : zlen (fed ++ lsub buf 0 copy) <= MG_MAXSIZE) by (rewrite zlen_app', Hchl; lia).
    eapply tdoW_bind.
    { exact (tdoW_sall O _ _ _ _ _ (td_comp_nf g2 s0 (fed ++ lsub buf 0 copy) O Hs2 Hm2 Hf2)
               (comp_nf vsnprintf gfuel p x0 X0 g2 s0 (fed ++ lsub buf 0 copy) Hf2 Hs2 Hm2)). }
    intros [g3 r]. apply tdoW_pointwise. intros s (Hk3 & E1 & E2 & E3 & E4 & E5).
    cbn [fst snd] in Hk3, E1, E2, E3, E4, E5. subst r. cbv beta iota.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    assert (Esk : zlen (skipn (Z.to_nat copy) buf) = zlen buf - copy) by (apply zlen_skipn; lia).
    rewrite <- Esk.
    pose proof E2 as (d3 & ops3 & u3 & codes3 & outs3 & added3 & _ & _ & _ & _ & _ & _ & _ & _ & Hsh3 & _).
    pose proof Hsh3 as (_ & _ & _ & _ & _ & _ & Hain3 & _).
    rewrite E3 in Hain3. change (zlen (@nil Z)) with 0 in Hain3.
    assert (Hf3 : zlen (fed ++ lsub buf 0 copy) + zlen (skipn (Z.to_nat copy) buf) <= MG_MAXSIZE)
      by (rewrite zlen_app', Hchl, Esk; lia).
    assert (Hfu3 : (if s_ain (g_strm g3) =? 0 then 0 else 1) + zlen (skipn (Z.to_nat copy) buf) < Z.of_nat n).
    { rewrite Esk. rewrite Nat2Z.inj_succ in Hfu.
      replace (if s_ain (g_strm g3) =? 0 then 0 else 1) with 0 by (rewrite <- Hain3; reflexivity).
      destruct (Z.eq_dec (s_ain (g_strm g)) 0) as [Ea0|Ea0].
      - pose proof (Hprog Ea0). pose proof (if01_bounds (s_ain (g_strm g) =? 0)). lia.
      - replace (s_ain (g_strm g) =? 0) with false in Hfu by (symmetry; apply Z.eqb_neq; exact Ea0).
        cbv iota in Hfu. lia. }
    eapply tdoW_conseq;
      [| exact (IH g3 s (fed ++ lsub buf 0 copy) (skipn (Z.to_nat copy) buf) O E2 (wmode_core g2 g3 E4 Hm2)
                  (ishape_keep g2 g3 E4 E5 Hi2) (wsrc_keep g2 g3 E5 E3 Hsh3 ltac:(intros _; exists o1; exact Eo2))
                  (bytes_ok_skipn _ _ Hb) ltac:(rewrite Esk; lia) Hf3 Hfu3) |];
      [intros s' Hs'; exact Hs' | intros a s' Ha; cbv beta in Ha |- *; rewrite Ha, Hk3; exact Hk2].
Qed.

(** gz_write of [len] bytes on a handle with buffers, within the fed bound: defined. *)
Lemma td_gz_write : forall (g : G) (s0 : GSt) (fed buf : list Z) (O : list bptr),
  wstate p x0 g s0 fed -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 -> zlen fed + zlen buf <= MG_MAXSIZE ->
  tdoW O (fun s => s = s0) (gz_write gops gfuel g buf (zlen buf)) (fun _ => O) (fun r _ => hb (fst r) = hb g).
Proof.
  intros g s0 fed buf O (Hs & Hm & Hi & Hw) Hb Hl Hf.
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  pose proof Hs as (d & ops & u & codes & outs & added & _ & _ & _ & _ & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _ & _ & _ & _ & _ & Hain & (Ha0 & Ha1) & _).
  unfold gz_write. cbn [gbind gret gzopsMg].
  replace (zlen buf =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g0 r0]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  unfold gz_seek_pending. rewrite Hm5. cbn [negb Z.eqb gret].
  eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O) (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply tdoW_ret. intros s ->. split; reflexivity. }
  intros [g1 r1]. apply tdoW_pointwise. intros s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (zlen buf <? g_size g) eqn:Esm.
  - (* small: copy into [in] *)
    eapply tdoW_bind.
    { apply (td_wbuf gfuel g s0 fed buf O Hs Hm Hi Hw Hb Hl Hf). pose proof (if01_bounds (s_ain (g_strm g) =? 0)).
      lia. }
    intros [g2 f]. cbv beta iota. apply tdoW_ret. intros s' H. exact H.
  - (* large: what is pending first, then the caller's buffer as next_in *)
    eapply (tdoW_bind O (fun s => s = s0)) with (O1 := fun _ => O)
      (Q := fun r s => hb (fst r) = hb g /\ (snd r = 0 /\ wsess p x0 (fst r) s fed /\ in_avail (fst r) = []
                       /\ gcore (fst r) = gcore g /\ srckeep g (fst r))).
    { destruct (negb (s_ain (g_strm g) =? 0)) eqn:Ea.
      - exact (tdoW_sall O _ _ _ _ _ (td_comp_nf g s0 fed O Hs Hm ltac:(lia))
                 (comp_nf vsnprintf gfuel p x0 X0 g s0 fed ltac:(unfold MG_MAXSIZE in *; lia) Hs Hm)).
      - apply tdoW_ret. intros s' ->. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Hs|].
        split; [| split; [reflexivity| apply srckeep_refl; reflexivity]].
        apply negb_false_iff, Z.eqb_eq in Ea. rewrite Ea in Hain.
        destruct (in_avail g); [reflexivity| unfold zlen in Hain; cbn in Hain; lia]. }
    intros [g2 r2]. apply tdoW_pointwise. intros s (Hk2 & E1 & E2 & E3 & E4 & E5).
    cbn [fst snd] in Hk2, E1, E2, E3, E4, E5.
    subst r2. cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    pose proof (wmode_core g g2 E4 Hm) as Hm2'.
    eapply tdoW_bind; [exact (td_wdir gfuel g2 s fed buf O ltac:(lia) E2 E3 Hm2' Hb Hl Hf)|].
    (* zlib 1.4 (s2): after the direct loop next_in points back at [in] (the handle's blocks are the same) *)
    intros [g3 f]. cbv beta iota. destruct f as [lft|]; cbv iota; apply tdoW_ret; intros s' H; cbn [fst] in H |- *.
    + rewrite H. exact Hk2.
    + transitivity (hb g3); [rewrite !hblk_eq; reflexivity|]. rewrite H. exact Hk2.
Qed.

End DLoopTD.
