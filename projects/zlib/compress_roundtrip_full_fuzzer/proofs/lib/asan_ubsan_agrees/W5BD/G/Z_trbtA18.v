(* W5BD clone (                         ,                       ): W5BR/G/Z_trbtA18.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trbtA18.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trbtA18.v from live:BOBB/Z_trbtA18.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb de856fd71edd1ba304edc53d700e4b02 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_bt16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.TreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.BuildTreeModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefBuildTree1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenBitlenModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.GenCodesModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_trrod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trcbA4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA9.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA_mid.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_trbtA_pbk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA11.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA14.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA16.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trbtA17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_bt segs m m' MU WM.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.disjoint_goal ::=
  cbv [disjoint_from fst snd]; simpl_sizes_goal; repeat match goal with |- _ /\ _ => split end; first [exact I | tlia].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation ONES := 18446744073709551615.
Import Z_tr_bt16 (res_ok, res_ok_0, res_ok_lor, res_ok_step, res_ok_bound, srliw1, ncl, ncl_length, ncl_zlength, ncl_nth, upd_comm, gc2_model', gc2_out).

Definition GC_HEAD : Z := 0x9b960.
Definition GC_BRL : Z := 0x9b9c0.
Definition GC_BRLX : Z := 0x9b9d8.
Definition GC_EXIT : Z := 0x9ba30.

Lemma ancl_write : forall (m : mem) A w0 nc i (w : word) v,
  u8arr bosegs m A (u16s (ncl w0 nc)) -> 1 <= i < 16 -> arr_len nc = 16 -> le2 w = le2 (wz v) ->
  u8arr bosegs (write_to_mem m (wa (A + 2 * i)) (le2 w)) A (u16s (ncl w0 (arr_set nc i v))).
Proof.
  intros m A w0 nc i w v ARR Hi Hn E.
  assert (EQ : u16s (ncl w0 (arr_set nc i v)) = u16s (upd (ncl w0 nc) (Z.to_nat i) w)).
  { unfold ncl. rewrite <- av16_upd by lia. rewrite (upd_comm (av16 nc 16) (Z.to_nat i) 0%nat) by lia. apply u16s_upd_le2. symmetry. exact E. }
  rewrite EQ. apply (u16arr_write bosegs); [exact ARR|]. rewrite ncl_length. lia.
Qed.
Ltac anc_store ARR w0 nc A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bosegs _ A (ncl w0 nc) idx (wa (A + 2 * idx)) ARR ltac:(rewrite ncl_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (ancl_write m0 A w0 nc idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "LNC" in pose proof (ncl_zlength w0 (arr_set nc idx v)) as LN;
      let LA := fresh "LNB" in pose proof (arr_len_set nc idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.
Lemma le2_wrap16 : forall x y, x = y -> le2 (wz x) = le2 (wz (wrap16 y)).
Proof. intros x y ->. apply le2_wz_mod. rewrite lo16_unsigned_wz, wrap16_mod, lo16_idem. reflexivity. Qed.

Definition agcR (T n mc Fr : Z) (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) (gp tp : word) :=
  mkR x1 x9 gp tp x5 x6 x7 x8 x9 x10 x11 (wz n) (wz (ONES - (Fr + 32))) (wz 16) (wz 2147483647) (wz 1) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz SHB) (wz (Z.shiftr Fr 3 + SHB)) (wz T) (wz mc) (wz (Fr + 32)).

Definition gc_slots (T : Z) (w264 : word) : list cell := [C8 (wz 0); C8 w264; C8 (wz (ONES - T))].

Notation WgcA T N Fr := [(T%Z, (T + 4 * N)%Z); ((Fr + 32)%Z, (Fr + 64)%Z)] (only parsing).

Section GC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition gcA_brl_post (T n mc Fr v : Z) (x1 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x17 m',
    ms' = MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 (wz v) x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_BRLX) fc None m' (seg_rom bosegs)
    /\ munch [] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'.

Lemma gcA_brl : forall (d : nat) (T n mc Fr c r l : Z) (x1 x7 x8 x9 x10 x11 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  mem_inv bosegs m -> Z.of_nat d = l - 1 -> 1 <= l <= 15 -> 0 <= c < 65536 -> res_ok r l ->
  evt bosegs (gcA_brl_post T n mc Fr (brl c r l) x1 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (agcR T n mc Fr x1 (wz c) (wz r) x7 x8 x9 x10 x11 (wz (l + 1)) x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_BRL) fc None m (seg_rom bosegs)).
Proof.
  induction d as [|d IH]; intros until m; intros MI Ed Rl Rc RO.
  - assert (l = 1) by lia. subst l.
    pose proof (res_ok_lor c r 1 ltac:(lia) RO) as RB. pose proof (res_ok_bound r 1 ltac:(lia) RO) as Rr.
    unfold agcR, GC_BRL. zstep. zs2. zstep. zstep. shl_norm. zs2. rewrite srliw1 by lia. zstep. br_cases K; [exfalso; lia|].
    rewrite land1_mod, Z.lor_comm. rewrite <- (brl_last c r) by lia.
    apply evt_done. unfold gcA_brl_post, agcR, GC_BRLX. exn_5. split; [reflexivity|]. split; [apply munch_refl|]. split; [apply wmono_refl| exact MI].
  - pose proof (res_ok_lor c r l ltac:(lia) RO) as RB. pose proof (res_ok_bound r l ltac:(lia) RO) as Rr. pose proof (res_ok_step c r l ltac:(lia) RO) as RO'.
    pose proof (brl_step c r l ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as ES. change (2 ^ 1) with 2 in ES, RO'.
    unfold agcR, GC_BRL. zstep. zs2. zstep. zstep. shl_norm. zs2. rewrite srliw1 by lia. zstep. br_cases K; [|exfalso; lia].
    rewrite land1_mod. change (2 ^ 1) with 2. rewrite (Z.lor_comm r). reg_as l (l - 1 + 1). rewrite ES.
    eapply evt_mono; [eapply (IH T n mc Fr (c / 2) (Z.lor (c mod 2) r * 2) (l - 1)); [exact MI| lia| lia| Z.div_mod_to_equations; lia| exact RO']|].
    intros ms' H. exact H.
Qed.

Definition gcA_iter_post (T N n mc Fr : Z) (w0 : word) (FC' DL nc' : arr)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x17 pcx m',
    ms' = MS (agcR T (n + 1) mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz pcx) fc None m' (seg_rom bosegs)
    /\ munch (WgcA T N Fr) m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL N)) /\ u8arr bosegs m' (Fr + 32) (u16s (ncl w0 nc')) /\ zsh bosegs m' (Fr + 32) 4
    /\ ((pcx = GC_HEAD /\ n + 1 <= mc) \/ (pcx = GC_EXIT /\ n = mc)).

Ltac gcA_latch n MU WM ARR NCA ZS :=
  let K3 := fresh "K3" in
  ustep GB_TRAP; zs2; zstep; zstep; br_cases K3;
  [ apply evt_done; unfold gcA_iter_post, agcR, GC_HEAD; exn_8; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; split; [exact ZS|]; left; split; [reflexivity| lia]
  | zstep; apply evt_done; unfold gcA_iter_post, agcR, GC_EXIT; exn_8; split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
    split; [exact ARR|]; split; [exact NCA|]; split; [exact ZS|]; right; split; [reflexivity| lia] ].

Lemma gcA_iter : forall (T N n mc Fr : Z) (w0 w264 : word) (FC DL nc : arr)
    (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u8arr bosegs m (Fr + 32) (u16s (ncl w0 nc)) -> zsh bosegs m (Fr + 32) 4 ->
  rw_cells bosegs m (bv_unsigned x9 + 256) (gc_slots T w264) -> mem_inv bosegs m ->
  (forall m', munch (WgcA T N Fr) m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> T mod 4 = 0 ->
  0 <= n <= mc -> mc < N -> 0 <= arr_get DL n <= 15 -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  evt bosegs (gcA_iter_post T N n mc Fr w0
               (if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) DL
               (if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1)))
               x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m)
      (MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  intros until m. intros ARR NCA ZS FR MI AM RT1 RT2 RN LFC LDL LNC F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SEPf9 AL4 Rn Rmc Rl RNC.
  pose proof (munch_refl (WgcA T N Fr) m) as MU. pose proof (wmono_refl bosegs m) as WM. unfold gc_slots in FR.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ.
  assert (ESH : shad (Fr + 32) = Z.shiftr Fr 3 + SHB + 4) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (F8 : (Fr + 32) mod 8 = 0) by (Z.div_mod_to_equations; lia).
  pose proof (u16arr_read bosegs m T (avct FC DL N) (2 * n + 1) _ (wa (T + n * 4 + 2)) ARR (avct_nth_dl FC DL N n ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDl.
  unfold agcR, GC_HEAD.

  zstep. shl_norm. zstep. ustep GB_TRAP. zstep. zstep. ck3. sl.
  zs. rewrite zx16_small by lia. zstep. br_cases K.
  -
    rewrite (proj2 (Z.eqb_eq _ 0) K).
    gcA_latch n MU WM ARR NCA ZS.
  - rewrite (proj2 (Z.eqb_neq _ 0) K).
    set (len := arr_get DL n) in *.
    pose proof (RNC len ltac:(lia)) as Rc.
    pose proof (u16arr_read bosegs m _ (ncl w0 nc) len _ (wa (Fr + 32 + len * 2)) NCA (ncl_nth w0 nc len ltac:(lia)) ltac:(lia) ltac:(f_equal; lia)) as RDc.

    ustep GB_TRAP. zstep. shl_norm. ustep GB_TRAP. zstep. ck3. sl.
    zstep. zs. rewrite zx16_small by lia. zstep.
    anc_store NCA w0 nc (Fr + 32) len (wrap16 (arr_get nc len + 1)) ltac:(apply le2_wrap16; reflexivity).
    zstep.
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callx (gcA_brl (Z.to_nat (len - 1)) T n mc Fr (arr_get nc len) 0 len) drop LNCZ end.
    1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ exact Rc. } 1:{ apply res_ok_0. lia. }
    rewrite <- bi_reverse_brl by lia.
    unfold agcR, GC_BRLX. ck3. sl.
    ct_store_fc ARR FC DL N T n (wrap16 (bi_reverse (arr_get nc len) len)) ltac:(apply le2_wrap16; reflexivity).
    gcA_latch n MU WM ARR NCA ZS.
Qed.

Definition gcA_loop_post (s : deflate_state) (t : tree_id) (T N mc Fr : Z) (w0 w264 : word) (DL HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x5 x6 x7 x10 x11 x17 FC' nc' m',
    ms' = MS (agcR T (mc + 1) mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_EXIT) fc None m' (seg_rom bosegs)
    /\ munch (WgcA T N Fr) m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' T (u16s (avct FC' DL N)) /\ u8arr bosegs m' (Fr + 32) (u16s (ncl w0 nc')) /\ zsh bosegs m' (Fr + 32) 4
    /\ rw_cells bosegs m' (bv_unsigned x9 + 256) (gc_slots T w264)
    /\ R = bt_upd s t FC' DL HP HL HM DP BC OL SL MC /\ arr_len FC' = N /\ (forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).

Lemma gcA_loop : forall (f : nat) (s : deflate_state) (t : tree_id) (T N n mc Fr : Z) (w0 w264 : word) (FC DL nc HP : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z) (R : deflate_state) (m0 : mem)
    (x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  u8arr bosegs m T (u16s (avct FC DL N)) -> u8arr bosegs m (Fr + 32) (u16s (ncl w0 nc)) -> zsh bosegs m (Fr + 32) 4 ->
  rw_cells bosegs m (bv_unsigned x9 + 256) (gc_slots T w264) -> mem_inv bosegs m ->
  munch (WgcA T N Fr) m0 m -> wmono bosegs m0 m -> (forall m', munch (WgcA T N Fr) m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  dl_As L + 212 <= T -> T + 4 * N <= dl_As L + 2904 -> 0 <= N <= 573 -> arr_len FC = N -> arr_len DL = N -> arr_len nc = 16 ->
  0 < Fr -> Fr mod 64 = 0 -> Fr + 128 < 2^47 ->
  (Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) -> (dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) ->
  (Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) ->
  dl_As L + 5968 <= bv_unsigned x9 -> bv_unsigned x9 + 480 <= 2^47 -> Fr + 128 <= bv_unsigned x9 -> T mod 4 = 0 ->
  Z.of_nat f = mc + 1 - n -> 0 <= n <= mc -> mc < N -> (forall i, 0 <= i <= mc -> 0 <= arr_get DL i <= 15) -> (forall k, 1 <= k <= 15 -> 0 <= arr_get nc k < 65536) ->
  (forall i, 0 <= i < N -> 0 <= arr_get FC i < 65536) ->
  R = gen_codes_loop2 f (bt_upd s t FC DL HP HL HM DP BC OL SL MC) t nc mc n ->
  evt bosegs (gcA_loop_post s t T N mc Fr w0 w264 DL HP HL HM DP BC OL SL MC R x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp F fc m0)
      (MS (agcR T n mc Fr x1 x5 x6 x7 x8 x9 x10 x11 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 gp tp) F (wz GC_HEAD) fc None m (seg_rom bosegs)).
Proof using AF INs LAY.
  induction f as [|f IH]; intros until m; intros ARR NCA ZS FR MI MU WM AM RT1 RT2 RN LFC LDL LNC F0 F64 FH SEPfs SEPsA SEPfA SP9 SPH SEPf9 AL4 Ef Rn Rmc RDL RNC RFC ER.
  { exfalso. lia. }
  pose proof (gc2_model' s t FC DL HP HL HM DP BC OL SL MC f nc mc n R ER ltac:(lia)) as ER'. clear ER.
  pose proof (avct_zlength FC DL N ltac:(lia)) as LCT. pose proof (ncl_zlength w0 nc) as LNCZ. pose proof (bt_sub_fp_refl (WgcA T N Fr)) as SUBr.
  assert (ESH : shad (Fr + 32) = Z.shiftr Fr 3 + SHB + 4) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  set (FC' := if arr_get DL n =? 0 then FC else arr_set FC n (wrap16 (bi_reverse (arr_get nc (arr_get DL n)) (arr_get DL n)))) in *.
  set (nc' := if arr_get DL n =? 0 then nc else arr_set nc (arr_get DL n) (wrap16 (arr_get nc (arr_get DL n) + 1))) in *.
  assert (LFC' : arr_len FC' = N) by (subst FC'; destruct (arr_get DL n =? 0); [exact LFC| rewrite arr_len_set; exact LFC]).
  assert (LNC' : arr_len nc' = 16) by (subst nc'; destruct (arr_get DL n =? 0); [exact LNC| rewrite arr_len_set; exact LNC]).
  assert (RNC' : forall k, 1 <= k <= 15 -> 0 <= arr_get nc' k < 65536).
  { intros k Hk. subst nc'. destruct (arr_get DL n =? 0); [apply RNC; exact Hk|].
    destruct (Z.eq_dec (arr_get DL n) k) as [<-|NE]; [rewrite arr_get_set_same by (pose proof (RDL n ltac:(lia)); lia); apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RNC; exact Hk]. }
  assert (RFC' : forall i, 0 <= i < N -> 0 <= arr_get FC' i < 65536).
  { intros i Hi. subst FC'. destruct (arr_get DL n =? 0); [apply RFC; exact Hi|].
    destruct (Z.eq_dec n i) as [<-|NE]; [rewrite arr_get_set_same by lia; apply SendModel.wrap16_range'| rewrite arr_get_set_other by exact NE; apply RFC; exact Hi]. }
  pose proof (avct_zlength FC' DL N ltac:(lia)) as LCT'. pose proof (ncl_zlength w0 nc') as LNCZ'. unfold gc_slots in FR.
  callx (gcA_iter T N n mc Fr w0 w264 FC DL nc) drop ARR NCA ZS.
  1:{ exact ARR. } 1:{ exact NCA. } 1:{ exact ZS. } 1:{ unfold gc_slots; exact FR. } 1:{ exact MI. } 1:{ exact (AM_shift RT Σ _ _ _ _ SUBr MU WM AM). }
  1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact RN. } 1:{ exact LFC. } 1:{ exact LDL. } 1:{ exact LNC. }
  1:{ exact F0. } 1:{ exact F64. } 1:{ exact FH. } 1:{ exact SEPfs. } 1:{ exact SEPsA. } 1:{ exact SEPfA. }
  1:{ exact SP9. } 1:{ exact SPH. } 1:{ exact SEPf9. } 1:{ exact AL4. }
  1:{ exact Rn. } 1:{ exact Rmc. } 1:{ apply RDL. lia. } 1:{ exact RNC. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> K]|[-> K]] end.
  - match goal with HFR : rw_cells bosegs ?mm (bv_unsigned x9 + 256) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH s t T N (n + 1) mc Fr w0 w264 FC' DL nc' HP HL HM DP BC OL SL MC R m0);
      [eassumption| eassumption| eassumption| unfold gc_slots; exact HFR| eassumption| exact MU| exact WM| exact AM| exact RT1| exact RT2| exact RN| exact LFC'| exact LDL| exact LNC'
      | exact F0| exact F64| exact FH| exact SEPfs| exact SEPsA| exact SEPfA| exact SP9| exact SPH| exact SEPf9| exact AL4| lia| lia| exact Rmc| exact RDL| exact RNC'| exact RFC'| exact ER'] end.
  - rewrite gc2_out in ER' by lia. subst n.
    apply evt_done. unfold gcA_loop_post. exn_6. exists FC', nc'. eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [unfold gc_slots; assumption|]. split; [exact ER'|]. split; [exact LFC'| exact RFC'].
Qed.
End GC.
