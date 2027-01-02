(** * GzC2W.PGzwriteMg — gzwrite's contract in minigzip's image at zlib 1.4 (             S2, 2026-11-12; a RE-WALK
(* reloc_lits: moved to the unpatched link (             ) *)
      of        's 1.3.1 text of 2026-11-03)

    gzio_fuzzer does not link gzwrite (GzContracts' [gz_fn] has no entry for it); minigzip does, at 0x16e0c
    (gzwrite.c 1.4).  NULL, a handle not writing, and a set error that is not a retry ([again] = 0) return 0 before
    any frame; then a 32-byte frame saving ra, s0, s1 and s2; gz_error(state, Z_OK, NULL) (1.4: every write API call
    clears the error first); the (int)len < 0 test (never taken: [len] below 2^31); gz_write(state, buf, len) and
    its result sign-extended.  The model is [GzWrite.gzwrite]; the statement [gzwrite_stmt] is
    [GzContracts.gzfwrite_stmt]'s form at gzwrite's pc and a stack [stk_gzwrite] holding gz_write's and gz_error's
    under the 32-byte frame.  The template: gzio's GzC2W/PGzPuts at 1.4 (g-residue, 2026-11-07), whose entry is the
    same code; gz_error over GzC2W.C2WErr14's kit.  [api_of_w_mg] is a real copy of gzio's GzC2W/PGzFlush's. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep Mem Cells ZBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall GzKeep GzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC3 Require Import PGzPrintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzC2W Require Import C2WErr14.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition gzwrite_pc : Z := (symaddr Symbols.Plain.s_gzwrite).

(** A write handle's [api_ok] from its parts (gzio's GzC2W/PGzFlush's [api_of_w]). *)
Lemma api_of_w_mg : forall {ptr DS IS : Type} (g : gzst ptr DS IS),
  g_mode g = GZ_WRITE -> fresh_ok g -> msg_ok g -> out_ok g -> src_ok g -> room_ok g ->
  (s_ain (g_strm g) <> 0 -> in_off g = 0) -> src_in g -> size_want g -> api_ok (Some g).
Proof.
  (* 1.4, P1 (as gzio's GzC2W/PGzFlush.api_of_w): wr_api's src clause is unpremised (src_in), its size clause appended *)
  intros ptr DS IS g Hm Hfr Hmsg Hout Hsrc Hroom Hflat Hsi Hsw g' E. injection E as <-.
  split; [exact Hsrc|]. split.
  - intros _. split; [exact Hfr|]. split; [exact Hroom|]. split; [exact Hsi|].
    split; [exact Hmsg| split; [exact Hout| split; [exact Hflat | exact Hsw]]].
  - intros Hr. exfalso. rewrite Hm in Hr. unfold GZ_WRITE, GZ_READ in Hr. discriminate.
Qed.

Lemma swrap32_small_mg : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

(** sext.w of a C int's word. *)
Lemma sextw_mg : forall v, - 2 ^ 31 <= v < 2 ^ 31 -> bv_swrap 32 (Z.land v 18446744073709551615 + 0) = v.
Proof.
  intros v Hv. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  transitivity (bv_swrap 32 v); [| apply swrap32_small_mg; exact Hv].
  unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  f_equal. rewrite (Zplus_mod (v mod 2 ^ 64)), (Zplus_mod v). f_equal. f_equal.
  rewrite (Z.mod_eq v (2 ^ 64)) by lia.
  replace (v - 2 ^ 64 * (v / 2 ^ 64)) with (v + (- (2 ^ 32 * (v / 2 ^ 64))) * 2 ^ 32) by lia.
  apply Z_mod_plus_full.
Qed.

Section GW.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable stk_gzwrite : Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
(* zlib 1.4: the entry gz_error(state, Z_OK, NULL), and the stream state and the fd's write permission across it *)
Hypothesis Hzrd_keep : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri_keep : zri_keep_law psegs addr zri iblocks.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
Hypothesis ERR : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.
Hypothesis Hwrite : gz_write_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis Hstk_write : 32 + stack_of FGz_write <= stk_gzwrite.
Hypothesis Hstk_err : 32 + stack_of FGz_error <= stk_gzwrite.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned' := (owned dblocks iblocks).

(** gzwrite(file, buf, len) for [len] below 2^31: the [len] bytes [bs] readable at [Bf] in the caller's frame. *)
Definition gzwrite_stmt : Prop :=
  forall (f : option G) (file Bf len : Z) (bs : list Z),
  0 <= len < 2 ^ 31 -> zlen bs = len -> Forall (fun c => 0 <= c < 256) bs ->
  gz_room f len -> api_ok f ->
  call_contract psegs env frame gzwrite_pc stk_gzwrite (owned' f) (gzwrite gops gfuel f bs len) [] []
    (fun r => owned' (fst r))
    (fun _ s m sp a0 a1 a2 _ _ _ _ _ =>
       at_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0
       /\ bytes_at psegs m Bf (gz_bytes bs) /\ a1 = wz Bf /\ a2 = wz len
       /\ bv_unsigned sp <= Bf /\ wr_okf wr_ok s f /\ 0 < Bf /\ Bf + len < 2 ^ 63)
    (res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f len file).

(** Back from a callee called at the 32-byte frame's sp (gzio's PGzPuts.ps_call_step at this frame). *)
Lemma pw_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 s1 s2 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -32)) [] ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s2. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

Theorem gzwrite_ok : gzwrite_stmt.
Proof.
  unfold gzwrite_stmt, call_contract. intros f file Bf len bs Hlen Ebs Hbr Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hbf & Ha1 & Ha2 & HspB & Hwok & HB0 & HB1) Hlo Hsp Hfc.
  subst a1 a2. unfold gzwrite_pc.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_write) as Hsn_w. pose proof (Hstk_nn FGz_error) as Hsn_e.
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply sp_minus_c3; lia).
  unfold implM. apply impl_from_evt.
  destruct f as [g|].
  2:{ (* NULL: 0 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file.
    zstep. first [if_lit | br K].
    do 2 zstep. ileave.
    unfold gzwrite. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact I]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; lia | intros g' E; discriminate]. }
  (* a handle *)
  destruct (proj2 Hf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & Ok26).
  pose proof Ok26 as Hag0. unfold in_int in Hag0.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf as Hfc0. destruct Hfc0 as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz Hdisj Hrng.
  apply head_again_c4 in Hhead.
  zstep. br K0.
  (* mode: lw a3,24(a0); lui; addiw; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: 0 *)
    zstep. zstep. zstep. ileave.
    unfold gzwrite. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [rewrite gzw_wz; reflexivity | exact Hf]|].
    split; [cbn [snd]; lia|].
    split; [apply gz_step_same; lia | exact Hapi]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* 0x16e30, reached with err 0 or with a retry pending; a3 holds what was tested last: abstract that leaf of the
     register file, and state the rest of the walk from pc 0x16e30 (93744) *)
  lazymatch goal with
  | |- evt ?sg ?Q (MS ?R ?xF _ ?xfc ?xo ?xm ?xrom) =>
    (let symaddr_p1 := constr:(symaddr (Symbols.Plain.s_gzwrite + 0x24)%Z) in lazymatch R with
    | context CR [Some (Z_to_bv 64 (g_mode g))] =>
      assert (TAIL : not_writing g = false -> forall a3v : word,
                     ltac:(let R' := context CR [Some a3v] in
                           exact (evt sg Q (MS R' xF (Z_to_bv 64 symaddr_p1) xfc xo xm xrom))))
    end)
  end.
  { intros Hnw a3v.
    pose proof (keep_intro _ Hbf) as KBf. pose proof (keep_intro _ Hf) as Kf.
    clear Hbf Hf Hhead.
    (* the frame: add sp,sp,-32; sd ra / s0 / s1 / s2 *)
    pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    carve_frame 32%nat Hst.
    apply (rw_cells_split_CB psegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
    cbn [mk_CB_cells app] in FR.
    do 5 zstep.
    unfold keep in KBf, Kf.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (Henv1 : env c s mm (owned' (Some g)) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo);
      [ eapply (Lpush c s m mm _ sp _ tp lo Henv);
        [ rewrite Esp; lia
        | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
        | exact WM | assumption ]
      | ];
      assert (Hfr1 : frame c s s m mm sp []) by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
      assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
        by (intros x Hx; apply MU; cbn; split; [lia | exact I]);
      assert (Hf1 : gzf' s mm file (Some g));
      [ eapply (gzf_frame_src addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
          [exact Kf | intros g' E; exact (proj1 (Hapi g' E)) | exact MU | exact WM | apply stack_disj_c3; exact Hssep]
      | ]
    end.
    clear MU WM.
    assert (Hpop : forall s' (m' : mem) O cs,
              env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo -> rw_cells psegs m' (bv_unsigned sp + -32) cs ->
              cells_size cs = 32%nat -> env c s' m' O sp tp lo).
    { intros s' m' O cs He FR' Hcs. eapply (Lpop _ _ _ _ _ _ _ _ _ _ _ He Henv).
      - rewrite Esp. lia.
      - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR') as Hs2. rewrite Hcs in Hs2.
        change (Z.of_nat 32) with 32 in Hs2. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hs2 by lia.
        exact Hs2. }
    (* the handle's pieces in the framed memory *)
    pose proof Hf1 as Hf1c. destruct Hf1c as [[_ Hrel1] _].
    destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                       & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    pose proof (keep_intro _ Hhead1) as Khead. pose proof (keep_intro _ Hzs1) as Kzs.
    pose proof (keep_intro _ Hfields1) as Kfields. pose proof (keep_intro _ Hmem1) as Kmem.
    pose proof (keep_intro _ Hz1) as Kz. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
    (* mv s1,a1; mv s0,a0; li a1,0; mv s2,a2; li a2,0; jal gz_error *)
    do 6 zstep. ileave.
    unfold gzwrite. rewrite Hnw. cbv iota.
    rewrite gbind_mbind.
    eapply implM_bind.
    { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
      unfold keep in Khead, Kzs, Kfields, Kmem, Kz.
      pose proof Kmem as (_ & _ & _ & Hpath1 & _).
      assert (HA0 : 0 < addr (g_self g)) by lia.
      assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
      destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
      pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                    pad01 pad11 ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 HAhi Ok25 (path_in_nomsg dblocks iblocks g)
                    (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok (msg_rng addr dblocks iblocks g Hrng1)) as EC.
      cbv zeta in EC. unfold call_contract in EC.
      pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
      change (Z_to_bv 64 (symaddr Symbols.Plain.s_gz_error)) with (Z_to_bv 64 (gzio_pc FGz_error)).
      eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc].
      - cbv beta iota. split; [rewrite <- Hfile; exact Khead|]. split; [exact (conj (proj1 Hpath1) Ok24)|].
        split; [rewrite <- Hfile; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
      - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros g1' st1 ms1 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
    destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
    pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Plain.s_gzwrite + 0x50)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Plain.s_gzwrite + 0x50)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    unfold keep in Khead, Kzs, Kfields, Kmem, Kz.
    lazymatch type of FR with rw_cells _ ?mf _ _ =>
      destruct (pw_call_step c s s st1 m mf m2 sp ra s0 s1 s2 Hfr1 Hfr2 FR Hab1 Esp) as (Hfr3 & FR3 & Hab3)
    end.
    rewrite Hfile in Kzs, Kz.
    pose proof (rel_err0_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keep Hzri_keep
                  _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                  pad01 pad11 p11 p21 Hmw Hsrc Kzs Kfields Kmem Kz Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
    rewrite <- Hfile in Hrel2.
    set (g1 := set_msg None (set_err err' (set_have have' g))) in *.
    assert (Hf2 : gzf' st1 m2 file (Some g1)).
    { split; [split; [exact Hfile | exact Hrel2] |]. intros g0 E. injection E as <-.
      split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
      unfold GZ_STATE_SIZE. split; lia. }
    pose proof (api_ok_err0 g have' err' Hmw Hapi) as Hapi1. fold g1 in Hapi1.
    assert (Emd1 : g_mode g1 = g_mode g) by reflexivity.
    assert (Efd1 : g_fd g1 = g_fd g) by reflexivity.
    assert (Hu1 : gz_used g1 <= gz_used g) by apply Z.le_refl.
    assert (Hx1 : x_pos (g_x g) <= x_pos (g_x g1)) by apply Z.le_refl.
    assert (Hmw1 : g_mode g1 = GZ_WRITE) by (rewrite Emd1; exact Hmw).
    destruct (Hapi1 g1 eq_refl) as (Hsrc1 & Hwa1 & _).
    destruct (Hwa1 Hmw1) as (Hfresh1 & Hroom1 & Hsi1 & Hmsg1 & Hout1 & Hflat1 & Hsw1).
    assert (Henv2' : env c st1 m2 (owned' (Some g1)) (Z_to_bv 64 (bv_unsigned sp + -32)) tp lo) by exact Henv2.
    assert (Hbf2 : bytes_at psegs m2 Bf (gz_bytes bs)).
    { eapply bytes_at_agree; [exact KBf|]. intros x Hx. apply Hab3. lia. }
    unfold implM. apply impl_from_evt.
    (* (int)len < 0 never: bltz s2 *)
    zstep.
    assert (Hlts : bv_lts (wz len) (wz 0) = false)
      by (rewrite bv_lts_zero_r, unsigned_lit by lia; apply Z.leb_gt; lia).
    rewrite Hlts.
    first [if_lit | cbv iota].
    (* gz_write(state, buf, len): mv a2,s2; mv a0,s0; mv a1,s1; jal gz_write *)
    do 4 zstep. ileave.
    cbv beta.
    replace (len >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
    cbv iota.
    rewrite gbind_mbind. eapply implM_bind.
    { pose proof (Hwrite g1 file Bf len bs) as HW. unfold gz_contract, call_contract in HW. cbn [gzio_pc] in HW.
      eapply HW.
      - exact Hlen.
      - exact Ebs.
      - exact Hbr.
      - exact Hmw1.
      - intros g' E. injection E as <-. pose proof (Hroom g eq_refl) as Hr. unfold gz_used in Hu1. lia.
      - exact Hfresh1.
      - exact Hmsg1.
      - exact Hout1.
      - exact Hsrc1.
      - exact Hroom1.
      - exact Henv2'.
      - split; [split; [exact Hf2 | reflexivity] |].
        split; [exact Hbf2|].
        split; [reflexivity|]. split; [reflexivity|]. split; [rewrite Esp; lia|].
        split; [rewrite Efd1; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 (Hwok g eq_refl Hmw))|].
        split; [exact HB0 | exact HB1].
      - rewrite Esp. lia.
      - rewrite Esp. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc2. }
    intros [g2 r2] st2 ms2 Hpost.
    destruct Hpost as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & fc4 & m4 & Ems &
                       Hfc4 & Henv4 & Hfr5 & Hkp4 & HR4).
    subst ms2. destruct HR4 as (((Hd0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr01 & Hdir4 & Hxp4 & Hfl4).
    cbn [fst snd] in *.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Plain.s_gzwrite + 0x64)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Plain.s_gzwrite + 0x64)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    rewrite gzw_wz in Hd0. subst d0.
    destruct (pw_call_step c s st1 st2 m m2 m4 sp ra s0 s1 s2 Hfr3 Hfr5 FR3 Hab3 Esp) as (Hfr6 & FR4 & Hab4).
    unfold implM. apply impl_from_evt.
    (* j; ld ra / s0 / s1 / s2; add sp,sp,32 *)
    do 6 zstep.
    assert (Hv : - 2 ^ 31 <= r2 < 2 ^ 31) by lia.
    (* sext.w a0,a0 *)
    zstep.
    lazymatch goal with |- context [bv_swrap 32 ?e] =>
      replace (bv_swrap 32 e) with r2
        by (symmetry; first [apply (sextw_mg r2 Hv) | rewrite Z.add_0_r; apply swrap32_small_mg; exact Hv]) end.
    zstep. ileave. cbv beta iota. rewrite gret_mret. apply implM_ret. apply evt_done.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc4|].
    split; [eapply Hpop; [exact Henv4 | exact FR4 | reflexivity]|]. split; [exact Hfr6|]. split; [apply keeps_nil|].
    destruct Hwb4 as (Emd4 & Efd4 & Hsr4 & Hsi4 & Hsw4). destruct (Hsr4 Hsrc1 Hroom1) as [Hsrc4 Hroom4].
    split; [split; [rewrite gzw_wz; reflexivity | exact Hf4]|].
    split; [cbn [snd]; lia|].
    split.
    { split; [intros E; discriminate|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      split; [rewrite Emd4, Emd1; reflexivity|]. split; [rewrite Efd4, Efd1; reflexivity|].
      split; lia. }
    apply api_of_w_mg; [rewrite Emd4; exact Hmw1 | exact Hfr4' | exact Hmsg4 | exact Hout4 | exact Hsrc4 | exact Hroom4
                       | exact (Hfl4 Hflat1) | exact (Hsi4 Hsi1) | exact (Hsw4 Hsw1)]. }
  (* err: lw a3,120(a0); beqz a3 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K2.
  - (* no error: 0x16e30 *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K2. rewrite Z.land_ones in K2 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K2); lia. }
    apply TAIL. unfold not_writing. rewrite Hmw, Hew. reflexivity.
  - (* an error: again, lw a3,76(a0); beqz a3 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not a retry: 0 *)
      do 3 zstep. ileave.
      unfold gzwrite. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K2. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
      split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
      split; [split; [rewrite gzw_wz; reflexivity | exact Hf]|].
      split; [cbn [snd]; lia|].
      split; [apply gz_step_same; lia | exact Hapi].
    + (* a retry pending: 0x16e30 *)
      apply TAIL. unfold not_writing. rewrite Hmw.
      replace (g_err g =? Z_OK) with false
        by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K2; rewrite E; reflexivity).
      replace (g_again g =? 0) with false
        by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
      reflexivity.
Qed.

End GW.
