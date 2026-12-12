(*                        , TRIAL NOT-OFFICIAL (orders-1811): AS/MmapSim = our text +         's own edits to theories/Common/MmapSim.v, 3-way merged (proposal md5         ); the old text is kept aside *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import NArith ZArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence OmniEquivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run OmniRun.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import Mm.Mmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SimInv ExitSim PropExec CatSim CatExec SeqExec StreamSim AllocSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MmapComplete.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FO.P04 Require Import Mmap Mprotect.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MmapSim () := KReplay.lz_vm "##o%I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00!smK5State5Model00C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2AS7MmapSim7WithFP1<mmap_args_okI47Corelib4Init5Logic2eq00!s@29Datatypes4boo!tar>!ta$refusableK!tIA2C56Stdlib6ZArith6BinInt1Z2le!sB<3addC6!wCI3Sys2Mm4MmapBtask_unmapped_baseC!x2P?page_round_up_ZC45stdpp9bitvector;definitions;bv_unsigned!u~,7Numbers7BinNums1N02!sD=8positive!sKI3C!{AY6ms_gpr!wt<3nat!tP/!sE71!vjQ8!y?$top!s]S_vmmaps!{U83and00C!sA8notI!wv@2bv00!xAA7Z_to_bv!x=>Z01!sD@!x6H!siA3!~I:x!~%q8grant_ok!}{B1!tCoB!#5%-_gates!~IX!sm$off_al!}7$_b!smW;!t\%non_bC5!sfM7Syscall5w_is0!tHW!#6F$model!u3$7!siI6Checks!sp/A!sp$!x:%len_ok!#6s=tI!z7?0!s`<6modulo!~&Q9page_sizeC!#3`;orbC4!tC&4Bool!s'$=orb_false_iff!sd<4neg!xfXH!vR$noreserve_backed_ok!{Q]FO3P04!t+$@vm_gap_available!uX6>neg!uY/!tFgE!tF3_find!#>\;6option!#3[^!tK-<vm!t=$_bas!#>U<!tB'1!tBhB!tB/_sound!z`Ralloc!#:DT;region_fre!{B>app!#By<prod00!tERvm_!zq&!u_R7vm_mapsK!#9P:1!#9j8or0!#55W8gap_fits!#=B78eq_ind_r!|#+!#3v%:!s,%_dec;Z_lt_ge_dec!tj26Specif7sum!#F_%!#5G;geK!uN;1!s@83and!sA:2eq01!u$+9micromega9SatDivModCZ_mod_nonneg!s,&!tj<7div_mod!#G,<mul!sC=div!sC<=mod_pos_b!{y$!sM@neg!sM25!uL$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#?8<list02I!vd5:ZM!s1';!tv%!~t$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!u>N!sRO1!w2B1I!sFA!v~76VarMap1t!vp8!sD,1!sD@!xT7!sD,!tF75Tauto8GFormula08I!v{C7!sQ'0C!su;5eK!#;L>4uni!t\?4ki!~p%!t|D7!sJF4K!uHL1!z9>5PExpr!z;F3Op2!y9?!us$1!#=EC2!tZE!sIF3!sIE5!uHI!sMJ3!y'<8B!w,&!sH6!|x-CZ!sT$Checker!#?H&!sX?=!sX0!sR6!{h&4!#By5!#9]$5False00!#:W;2!usI4!#RI@C!#RI%_!#Wl,!#LqJ!#KL%9PlacementBlinux_place_exists!#@-P6kb_th!#V&Tkernel!#OaW!u%-!un\F!un/admissibl!sv]G!#Ef'_lt_two_pow_64!v6Q:!s_/!#X=?bv_wrap!sLA=!sL&_smal!#?x<>pow_pos!#A-B3pow!{_84True!#CS=:pow!t'&!#6hE5!sJF!#4?E7!v:A:bv_modulus!sOA@!|}'!|z+!#ekn!#Zh&_intro!#HB75proj2!zX\>!{P/is!#30his!#U55!t}%6!#JA$!~8W@!#U32!zI=leb!#gHQvm_backing_us!#NDR8vm_limit!#Y^<leb_le".
(* [comment removed for export] *)
Unset Lia Cache.
Unset Nia Cache.
Import ListNotations.
Open Scope bv_scope.

Section WithFP1.
Context {fx : FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma v_srli_div : forall (x : word) (sh : Z), (0 <= sh < 64)%Z ->
  bv_unsigned (v_srli x sh) = (bv_unsigned x / 2 ^ sh)%Z.
Proof.
  intros x sh Hsh. unfold v_srli.
  rewrite Z_to_bv_unsigned, bv_wrap64_mod.
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (u64_range x) as Hx.
  assert (Hp : (0 < 2 ^ sh)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hle : (bv_unsigned x / 2 ^ sh <= bv_unsigned x)%Z)
    by (apply Z.div_le_upper_bound; nia).
  assert (H0 : (0 <= bv_unsigned x / 2 ^ sh)%Z) by (apply Z.div_pos; lia).
  apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma step_sb_any : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) 1%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm))
            [Z_to_bv 8 (bv_unsigned (getr regs rs2))]) rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  rewrite <- N_to_le_bytes_1_small.
  apply (step_sb segs regs pc mem rom w rs1 rs2 imm); assumption.
Qed.

(* [comment removed for export] *)
Lemma step_sb_at : forall segs regs pc mem rom w (rs1 rs2 : reg) (imm : bv 12)
                          (a v : word) (b : byte),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store SZ1 rs1 rs2 imm, 4%Z) ->
  v_addi (getr regs rs1) (bv_signed imm) = a ->
  getr regs rs2 = v ->
  Z_to_bv 8 (bv_unsigned v) = b ->
  RiscvSemantics.store_ok segs mem a 1%nat = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) =
  MachineOk (mkst regs (v_addi pc 4) (wbytes mem a [b]) rom).
Proof.
  intros segs regs pc mem rom w rs1 rs2 imm a v b Hf He Hd Ha Hv Hb Hok.
  rewrite (step_sb_any segs regs pc mem rom w rs1 rs2 imm Hf He Hd).
  - rewrite Ha, Hv, Hb. reflexivity.
  - rewrite Ha. exact Hok.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wbytes_snoc : forall (bs : list byte) (m : word -> option byte)
                           (a : word) (b : byte),
  wbytes m a (bs ++ [b]) = wbytes (wbytes m a bs) (a + nat_to_word (length bs)) [b].
Proof.
  induction bs as [|x bs IH]; intros m a b.
  - cbn [app wbytes length]. rewrite word_add_0. reflexivity.
  - cbn [app wbytes length].
    rewrite IH. f_equal.
    rewrite word1_nat, nat_to_word_add_merge. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition zfill (a n : word) (m : word -> option byte) : word -> option byte :=
  zmem m a n.

Lemma zfill_out : forall a n m (x : word),
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  zfill a n m x = m x.
Proof. intros a n m x Hx. exact (zmem_out m a n x Hx). Qed.

(* [comment removed for export] *)
Lemma rdn_zfill_out : forall segs a n m (x : word) k,
  (bv_unsigned x + Z.of_nat k <= 2 ^ 64)%Z ->
  (bv_unsigned x + Z.of_nat k <= bv_unsigned a
   \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  rdn segs (zfill a n m) x k = rdn segs m x k.
Proof.
  intros segs a n m x k Hnw Hd. exact (rdn_zmem_out segs m a n x k Hnw Hd).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition munmap_model (addr n : word) (m : Model) : Model :=
  with_mmap_destroyed addr n (mmap_fixed_destroyed_next (m_vmmaps m) addr n) m.

(* [comment removed for export] *)
Lemma iv_subtract_outside : forall (b s : word) lo hi,
  (0 < bv_unsigned s)%Z -> (lo < hi)%Z ->
  (bv_unsigned b + bv_unsigned s <= lo \/ hi <= bv_unsigned b)%Z ->
  iv_subtract b s lo hi = [(b, s)].
Proof.
  intros b s lo hi Hs Hlh Hd. unfold iv_subtract. cbv zeta.
  destruct Hd as [Hd|Hd].
  - rewrite (proj2 (Z.ltb_lt (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_ge hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.min_l by lia. rewrite Z_to_bv_bv_unsigned. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned b) lo)) by lia.
    rewrite (proj2 (Z.ltb_lt hi (bv_unsigned b + bv_unsigned s))) by lia.
    rewrite Z.max_l by lia.
    replace (bv_unsigned b + bv_unsigned s - bv_unsigned b)%Z
      with (bv_unsigned s) by lia.
    rewrite !Z_to_bv_bv_unsigned. reflexivity.
Qed.

Lemma maps_subtract_exact : forall l (a n : word),
  (0 < bv_unsigned n)%Z ->
  (forall b s, In (b, s) l -> (0 < bv_unsigned s)%Z) ->
  (forall b s, In (b, s) l -> b = a -> s = n) ->
  (forall b s, In (b, s) l -> b <> a ->
     (bv_unsigned b + bv_unsigned s <= bv_unsigned a
      \/ bv_unsigned a + bv_unsigned n <= bv_unsigned b)%Z) ->
  maps_subtract l (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
  = map_remove l a.
Proof.
  induction l as [|[b s] r IH]; intros a n Hn Hpos Hu Hd; [reflexivity|].
  assert (IHr : maps_subtract r (bv_unsigned a) (bv_unsigned a + bv_unsigned n)
                = map_remove r a).
  { apply IH; [exact Hn
              | intros b' s' H; apply (Hpos b' s'); right; exact H
              | intros b' s' H; apply (Hu b' s'); right; exact H
              | intros b' s' H; apply (Hd b' s'); right; exact H]. }
  cbn [maps_subtract]. rewrite IHr.
  unfold map_remove. cbn [List.filter fst]. fold (map_remove r a).
  destruct (bv_eqb b a) eqn:E; cbn [negb].
  - apply bv_eqb_eq in E. subst b.
    rewrite (Hu a s (or_introl eq_refl) eq_refl).
    unfold iv_subtract. cbv zeta.
    rewrite (proj2 (Z.ltb_ge _ _) (Z.le_refl (bv_unsigned a))).
    rewrite (proj2 (Z.ltb_ge _ _) (Z.le_refl (bv_unsigned a + bv_unsigned n))).
    reflexivity.
  - assert (Hne : b <> a) by (intros ->; rewrite bv_eqb_refl in E; discriminate).
    rewrite (iv_subtract_outside b s); [reflexivity | | lia |].
    + exact (Hpos b s (or_introl eq_refl)).
    + exact (Hd b s (or_introl eq_refl) Hne).
Qed.

Definition mmap_model (a n : word) (m : Model) : Model :=
  with_vmmaps (mkVmMapsFull (vm_reserved (m_vmmaps m))
               ((a, n) :: vm_maps (m_vmmaps m))
               (vm_noaccess (m_vmmaps m))
               (vm_start_brk (m_vmmaps m))
               (vm_brk (m_vmmaps m))
               (vm_limit (m_vmmaps m))
               (vm_mmap_base (m_vmmaps m))
               (vm_init_sp (m_vmmaps m))) m.

(* [comment removed for export] *)
Definition page_round_up (len : word) : word :=
  Z_to_bv 64 (page_round_up_Z (bv_unsigned len)).

(* [comment removed for export] *)
Definition grant_ok (hint : word) (m : Model) (a : word) (n : Z) : bool :=
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a
  && (bv_unsigned a mod page_size =? 0)%Z && (0 <? bv_unsigned a)%Z
  && (bv_unsigned a + n <=? alloc_top (m_vmmaps m))%Z
  && region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n)
  && (vm_backing_used m + n <=? vm_limit (m_vmmaps m))%Z.

(* [comment removed for export] *)
Lemma grant_ok_intro : forall hint m a n,
  (0 < n)%Z -> (n mod page_size = 0)%Z ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true ->
  (vm_backing_used m + n <= vm_limit (m_vmmaps m))%Z ->
  grant_ok hint m a n = true.
Proof.
  intros hint m a n Hn Hnal Hpl Hbud.
  destruct (linux_place_is_admissible _ _ _ _ _ Hn Hnal Hpl)
    as (Hal & Hpos & Htop & Hfree).
  unfold grant_ok. rewrite Hpl, Hfree.
  rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.ltb_lt _ _) Hpos),
    (proj2 (Z.leb_le _ _) Htop), (proj2 (Z.leb_le _ _) Hbud).
  reflexivity.
Qed.

Lemma munmap_model_halted : forall addr n m, m_halted (munmap_model addr n m) = m_halted m.
Proof. reflexivity. Qed.
Lemma munmap_model_fs : forall addr n m, m_fs (munmap_model addr n m) = m_fs m.
Proof. reflexivity. Qed.
Lemma munmap_model_fd1chan : forall addr n m, fd1chan m -> fd1chan (munmap_model addr n m).
Proof. intros addr n m H. exact H. Qed.
Lemma munmap_model_no_lazy : forall addr n m,
  m_vm_lazy m = [] -> m_vm_lazy (munmap_model addr n m) = [].
Proof.
  intros addr n m Hlazy. unfold munmap_model, with_mmap_destroyed,
    vm_forget_range, with_vm_backing, with_vmmaps.
  cbn [m_vm_lazy]. rewrite Hlazy. reflexivity.
Qed.
Lemma mmap_model_halted : forall a n m, m_halted (mmap_model a n m) = m_halted m.
Proof. reflexivity. Qed.
Lemma mmap_model_fs : forall a n m, m_fs (mmap_model a n m) = m_fs m.
Proof. reflexivity. Qed.
Lemma mmap_model_fd1chan : forall a n m, fd1chan m -> fd1chan (mmap_model a n m).
Proof. intros a n m H. exact H. Qed.
Lemma mmap_model_lazy : forall a n m,
  m_vm_lazy (mmap_model a n m) = m_vm_lazy m.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma grant_ok_unpack : forall hint m a n,
  grant_ok hint m a n = true ->
  (bv_unsigned a mod page_size = 0)%Z /\ (0 < bv_unsigned a)%Z /\
  (bv_unsigned a + n <= alloc_top (m_vmmaps m))%Z /\
  region_free (vm_reserved (m_vmmaps m) ++ vm_maps (m_vmmaps m)) a (Z_to_bv 64 n) = true /\
  (vm_backing_used m + n <= vm_limit (m_vmmaps m))%Z.
Proof.
  intros hint m a n H. unfold grant_ok in H.
  rewrite !andb_true_iff in H.
  destruct H as [[[[[_ H1] H2] H3] H4] H5].
  apply Z.eqb_eq in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3.
  apply Z.leb_le in H5.
  auto 7.
Qed.

(* [comment removed for export] *)
Lemma grant_ok_place : forall hint m a n,
  grant_ok hint m a n = true ->
  linux_place_is (m_vmmaps m) (kb_thp (m_kernel m)) hint n a = true.
Proof.
  intros hint m a n H. unfold grant_ok in H.
  rewrite !andb_true_iff in H. tauto.
Qed.

Lemma region_free_cons : forall (b s : word) r (lo n : word),
  region_free ((b, s) :: r) lo n = true ->
  (bv_unsigned lo + bv_unsigned n <= bv_unsigned b
   \/ bv_unsigned b + bv_unsigned s <= bv_unsigned lo)%Z
  /\ region_free r lo n = true.
Proof.
  intros b s r lo n H. cbn [region_free] in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  split; [|exact H2].
  apply negb_true_iff in H1. unfold iv_overlap in H1.
  apply andb_false_iff in H1.
  destruct H1 as [H1 | H1]; [right | left]; apply Z.ltb_ge in H1; lia.
Qed.

(* [comment removed for export] *)
Lemma source_alloc_limit_val : source_alloc_limit = 0x400000000%Z.
Proof. vm_compute. reflexivity. Qed.
Lemma target_alloc_limit_val : target_alloc_limit = 0x8000000000%Z.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

Lemma in_arg3_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 3 = ms_gpr ms 3.
Proof. reflexivity. Qed.

Lemma in_arg4_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 4 = ms_gpr ms 4.
Proof. reflexivity. Qed.

Lemma in_arg5_sys_input : forall segs ms x8,
  in_arg (sys_input segs ms x8) 5 = ms_gpr ms 5.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Definition mmap_args_ok (ms : machine_state) : Prop :=
  ms_gpr ms 1 <> Z_to_bv 64 0 /\ ms_gpr ms 2 = Z_to_bv 64 3
  /\ ms_gpr ms 3 = Z_to_bv 64 34 /\ ms_gpr ms 4 = Z_to_bv 64 (-1)
  /\ ms_gpr ms 5 = Z_to_bv 64 0.

(* [comment removed for export] *)
Lemma mmap_args_ok_gates : forall ms,
  mmap_args_ok ms ->
  mmap_off_aligned_b (ms_gpr ms 5) = true /\
  mmap_anon_b (ms_gpr ms 3) = true /\
  w_is0 (ms_gpr ms 1) = false /\
  mmap_modeled_b (ms_gpr ms 2) (ms_gpr ms 3) (ms_gpr ms 5)
  = true.
Proof.
  intros ms (H1 & H2 & H3 & H4 & H5).
  split; [unfold mmap_off_aligned_b; rewrite H5; reflexivity|].
  split; [unfold mmap_anon_b; rewrite H3; reflexivity|].
  split; [unfold w_is0; apply bv_eqb_neq; exact H1|].
  unfold mmap_modeled_b. rewrite H2, H3, H5. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition munmap_args_ok (ms : machine_state) (model : Model) : Prop :=
  (bv_unsigned (ms_gpr ms 0) mod page_size = 0)%Z /\
  ms_gpr ms 1 <> Z_to_bv 64 0 /\
  (bv_unsigned (ms_gpr ms 0) + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= TASK_SIZE)%Z /\
  map_has (vm_maps (m_vmmaps model)) (ms_gpr ms 0)
    (page_round_up (ms_gpr ms 1)) = true.

(* [comment removed for export] *)
Definition munmap_eff (ms : machine_state) : SyscallEffect :=
  mkEffectU (Z_to_bv 64 0) [] [] [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))] [] [].

(* [comment removed for export] *)
Lemma syscall_spec_munmap : forall segs ms x8 model o,
  bv_unsigned x8 = 215%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> munmap_spec (ms_gpr ms 0) (ms_gpr ms 1) (sys_input segs ms x8) model o).
Proof.
  intros segs ms x8 model o Hno.
  unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input, Hno. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma munmap_check_modeled : forall ms model eff,
  munmap_args_ok ms model ->
  check_munmap (ms_gpr ms 0) (ms_gpr ms 1) eff model
  = match eff with
    | mkEffectU r [] [] us [] [] =>
        if errno_ret_in munmap_errnos r
        then match us with
             | [] => CheckOk model []
             | _ => CheckReject
             end
        else if w_is0 r
                && listNN_eqb us [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))]
        then CheckOk (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []
        else CheckReject
    | _ => CheckReject
    end.
Proof.
  intros ms model eff (Hal & Hlen & Hnw & Hhas).
  unfold check_munmap.
  rewrite (proj2 (Z.eqb_eq _ _) Hal).
  unfold w_is0 at 1. rewrite (bv_eqb_neq _ _ Hlen).
  cbn [negb orb]. cbv zeta.
  rewrite (proj2 (Z.ltb_ge _ _) Hnw). cbv beta iota.
  unfold page_round_up in Hhas. rewrite Hhas. reflexivity.
Qed.

Lemma munmap_ok : forall segs ms x8 model,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (munmap_eff ms)
        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
Proof.
  intros segs ms x8 model Hno Ha.
  apply (proj2 (syscall_spec_munmap _ _ _ _ _ Hno)). apply check_munmap_sound_ok.
  rewrite (munmap_check_modeled ms model _ Ha).
  unfold munmap_eff, w_is0.
  replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false by reflexivity.
  cbv beta iota. rewrite bv_eqb_refl.
  rewrite (proj2 (listNN_eqb_eq _ _) eq_refl). reflexivity.
Qed.

(* [comment removed for export] *)
Lemma munmap_fail_ok : forall segs ms x8 model e,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  In e munmap_errnos ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (errno_ret e) [] []) model []).
Proof.
  intros segs ms x8 model e Hno Ha HIn.
  apply (proj2 (syscall_spec_munmap _ _ _ _ _ Hno)). apply check_munmap_sound_ok.
  rewrite (munmap_check_modeled ms model _ Ha).
  rewrite errno_ret_in_intro by assumption. reflexivity.
Qed.

Lemma ENOMEM_in_munmap_errnos : In ENOMEM munmap_errnos.
Proof. left. reflexivity. Qed.

(* [comment removed for export] *)
Lemma munmap_ok_inv : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\
  ((exists e, In e munmap_errnos /\
     eff = mkEffect (errno_ret e) [] [] /\ model' = model)
   \/ (eff = munmap_eff ms /\
       model' = munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)).
Proof.
  intros segs ms x8 model eff model' evs Hno Ha Hspec.
  apply (proj1 (syscall_spec_munmap _ _ _ _ _ Hno)) in Hspec.
  apply check_munmap_complete_ok in Hspec.
  rewrite (munmap_check_modeled ms model eff Ha) in Hspec.
  destruct eff as [r ws zs us cs copyins]; destruct ws as [|? ?];
    [destruct zs as [|? ?]|]; try discriminate.
  destruct cs as [|? ?]; [destruct copyins as [|? ?]|]; try discriminate.
  destruct (errno_ret_in munmap_errnos r) eqn:He.
  - destruct us as [|? ?]; [|discriminate].
    inversion Hspec; clear Hspec; subst.
    apply errno_ret_in_true in He. destruct He as (e & HIn & ->).
    split; [reflexivity|]. left. exists e. auto.
  - destruct (w_is0 r
              && listNN_eqb us [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))])
      eqn:HC; [|discriminate].
    inversion Hspec; clear Hspec; subst.
    apply andb_true_iff in HC as [Hr Hus].
    unfold w_is0 in Hr. apply bv_eqb_eq in Hr; subst r.
    apply listNN_eqb_eq in Hus; subst us.
    split; [reflexivity|]. right. unfold munmap_eff. auto.
Qed.

Lemma munmap_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model Hno Ha Hspec.
  apply (proj1 (syscall_spec_munmap _ _ _ _ _ Hno)) in Hspec.
  apply (check_munmap_complete_unmodeled _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  rewrite (munmap_check_modeled ms model _ Ha) in Hspec.
  replace (errno_ret_in munmap_errnos (Z_to_bv 64 0)) with false in Hspec
    by reflexivity.
  cbv beta iota in Hspec.
  destruct (w_is0 (Z_to_bv 64 0)
            && listNN_eqb [] [(ms_gpr ms 0, page_round_up (ms_gpr ms 1))]);
    discriminate.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma syscall_spec_mmap : forall segs ms x8 model o,
  bv_unsigned x8 = 222%Z ->
  (syscall_spec (sys_input segs ms x8) model o
   <-> mmap_spec (ms_gpr ms 0) (ms_gpr ms 1) (ms_gpr ms 2) (ms_gpr ms 3)
         (ms_gpr ms 4) (ms_gpr ms 5) (sys_input segs ms x8) model o).
Proof.
  intros segs ms x8 model o Hno.
  unfold syscall_spec, dispatch.
  rewrite in_sysno_sys_input, Hno. reflexivity.
Qed.

Lemma ENOMEM_in_mmap_errnos : In ENOMEM mmap_errnos.
Proof. left. reflexivity. Qed.

Lemma mmap_errno_range : forall e,
  In e mmap_errnos -> (1 <= e)%Z /\ (e <= 4095)%Z.
Proof. intros e HIn. exact (errnos_ok_range mmap_errnos e eq_refl HIn). Qed.

(* [comment removed for export] *)
Definition mmap_refusable (ms : machine_state) (model : Model) : bool :=
  mmap_grant_refusable (ms_gpr ms 3) model (page_round_up_Z (bv_unsigned (ms_gpr ms 1))).

Lemma mmap_errnos_when_ok : forall b, errnos_ok (mmap_errnos_when b) = true.
Proof. destruct b; reflexivity. Qed.

Lemma mmap_errnos_when_incl : forall b e, In e (mmap_errnos_when b) -> In e mmap_errnos.
Proof. intros [|] e H; [exact H | destruct H]. Qed.

Lemma mmap_fail_ok : forall segs ms x8 model e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms -> In e (mmap_errnos_when (mmap_refusable ms model)) ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect (errno_ret e) [] []) model []).
Proof.
  intros segs ms x8 model e Hno Ha HIn Hdecl.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  apply (proj2 (syscall_spec_mmap _ _ _ _ _ Hno)). apply check_mmap_sound_ok.
  unfold check_mmap. cbv beta.
  rewrite Hoff, Hanon, Hl, Hmb. cbn [negb]. cbv beta iota zeta.
  apply mmap_errnos_when_incl in HIn.
  rewrite Hdecl.
  rewrite errno_ret_in_intro by assumption. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma grant_not_errno : forall b hint model a n,
  (0 <= n)%Z -> grant_ok hint model a n = true ->
  errno_ret_in (mmap_errnos_when b) a = false.
Proof.
  intros b hint model a n Hn Hg.
  destruct (grant_ok_unpack _ _ _ _ Hg) as (_ & _ & Hce & _).
  apply errno_ret_in_below; [apply mmap_errnos_when_ok|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma grant_not_errno_all : forall hint model a n,
  (0 <= n)%Z -> grant_ok hint model a n = true ->
  errno_ret_in mmap_errnos a = false.
Proof.
  intros hint model a n Hn Hg.
  destruct (grant_ok_unpack _ _ _ _ Hg) as (_ & _ & Hce & _).
  apply errno_ret_in_below; [reflexivity|].
  alloc_top_bounds. unfold two_pow_64 in *. lia.
Qed.

Lemma mmap_succ_ok : forall segs ms x8 model a,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  syscall_spec (sys_input segs ms x8) model
    (Ok (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])
        (mmap_model a (page_round_up (ms_gpr ms 1)) model) []).
Proof.
  intros segs ms x8 model a Hno Ha Hdecl Hg.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  destruct Ha as (_ & _ & Hflags & _ & _).
  apply (proj2 (syscall_spec_mmap _ _ _ _ _ Hno)). apply check_mmap_sound_ok.
  unfold check_mmap. cbv beta.
  rewrite Hoff, Hanon, Hl, Hmb. cbn [negb]. cbv beta iota zeta.
  rewrite Hdecl.
  rewrite (grant_not_errno_all (ms_gpr ms 0) model a
             (page_round_up_Z (bv_unsigned (ms_gpr ms 1))));
    [ | apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia
      | exact Hg ].
  unfold grant_ok in Hg. rewrite !andb_true_iff in Hg.
  destruct Hg as [[[[[Hp H1] H2] H3] H4] H5].
  rewrite Hflags.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false)
    by (vm_compute; reflexivity).
  unfold mmap_noreserve_backed_ok, with_mmap_backing. rewrite Hnr.
  rewrite Hp, H5.
  unfold page_round_up. cbn [listNN_eqb]. rewrite !bv_eqb_refl.
  reflexivity.
Qed.

Lemma mmap_ok_inv : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\
  ((exists e, In e mmap_errnos /\ eff = mkEffect (errno_ret e) [] []
      /\ model' = model) \/
   (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true
      /\ eff = mkEffect a [] [(a, page_round_up (ms_gpr ms 1))]
      /\ model' = mmap_model a (page_round_up (ms_gpr ms 1)) model)).
Proof.
  intros segs ms x8 model eff model' evs Hno Ha Hspec.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  destruct Ha as (_ & _ & Hflags & _ & _).
  apply (proj1 (syscall_spec_mmap _ _ _ _ _ Hno)) in Hspec.
  apply check_mmap_complete_ok in Hspec.
  unfold check_mmap in Hspec. cbv beta in Hspec.
  rewrite Hoff, Hanon, Hl, Hmb in Hspec. cbn [negb] in Hspec.
  destruct (place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
              (page_round_up_Z (bv_unsigned (ms_gpr ms 1)))) eqn:Hdecl;
    [discriminate|].
  rewrite Hflags in Hspec.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false)
    by (vm_compute; reflexivity).
  unfold mmap_noreserve_backed_ok, with_mmap_backing in Hspec.
  rewrite Hnr in Hspec.
  destruct eff as [r ws zs us cs copyins].
  cbv beta iota zeta in Hspec.
  destruct ws as [|w ws]; [|discriminate].
  destruct us as [|u us]; [|discriminate].
  destruct cs as [|c cs]; [|discriminate].
  destruct copyins as [|copyin copyins]; [|discriminate].
  match type of Hspec with
  | (if errno_ret_in ?es r then _ else _) = _ =>
      destruct (errno_ret_in es r) eqn:Herr; rewrite ?Herr in Hspec; cbv beta iota in Hspec
  end.
  - destruct zs as [|z zs]; [|discriminate].
    inversion Hspec; subst.
    split; [reflexivity|]. left.
    apply errno_ret_in_true in Herr. destruct Herr as (e & HIn & ->).
    exists e. split; [|auto]. exact HIn.
  - destruct (linux_place_is (m_vmmaps model) (kb_thp (m_kernel model))
                (ms_gpr ms 0) (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) r
              && (vm_backing_used model
                  + page_round_up_Z (bv_unsigned (ms_gpr ms 1))
                  <=? vm_limit (m_vmmaps model))%Z) eqn:Hcond;
      rewrite ?Hcond in Hspec.
    2:{ rewrite andb_false_l in Hspec. discriminate. }
    destruct (listNN_eqb zs
                [(r, Z_to_bv 64 (page_round_up_Z (bv_unsigned (ms_gpr ms 1))))]) eqn:Hzs;
      rewrite ?Hzs in Hspec.
    2:{ rewrite andb_false_r in Hspec. discriminate. }
    cbn [andb] in Hspec.
    apply listNN_eqb_eq in Hzs. subst zs.
    inversion Hspec; subst.
    split; [reflexivity|]. right.
    exists r. split; [|split].
    + apply andb_true_iff in Hcond as [Hpl Hbud].
      apply (grant_ok_intro _ _ _ _ (proj1 (mmap_grant_len_ok _ Hl))
               (proj2 (mmap_grant_len_ok _ Hl)) Hpl).
      now apply Z.leb_le.
    + unfold page_round_up. reflexivity.
    + reflexivity.
Qed.

(* [comment removed for export] *)
Lemma mmap_grant_not_refusal : forall segs ms model x8 a,
  bv_unsigned x8 = 222%Z ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  refusal_b (sys_input segs ms x8) model a = false.
Proof.
  intros segs ms model x8 a Hno Hg. unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[mmap_errnos].
  change (errno_ret_in mmap_errnos a = false).
  apply (grant_not_errno_all (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1)))); [|exact Hg].
  apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia.
Qed.

Lemma mmap_errno_refusal : forall segs ms model x8 e,
  bv_unsigned x8 = 222%Z -> In e mmap_errnos ->
  refusal_b (sys_input segs ms x8) model (errno_ret e) = true.
Proof.
  intros segs ms model x8 e Hno He. unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[mmap_errnos].
  change (errno_ret_in mmap_errnos (errno_ret e) = true). apply errno_ret_in_intro. exact He.
Qed.

Lemma mmap_family_off : forall segs ms x8,
  bv_unsigned x8 = 222%Z -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true.
Proof. intros segs ms x8 Hno. unfold injected_family_off. rewrite in_sysno_sys_input, Hno. reflexivity. Qed.

(*                                                                                                             
   injected ENOMEM of an allowed unmap is a SPURIOUS refusal *)
Lemma munmap_family_off : forall segs ms x8,
  bv_unsigned x8 = 215%Z -> injected_family_off alloc_forced_cfg (sys_input segs ms x8) = true.
Proof. intros segs ms x8 Hno. unfold injected_family_off. rewrite in_sysno_sys_input, Hno. reflexivity. Qed.

Lemma munmap_eff_not_refusal : forall segs ms model x8,
  bv_unsigned x8 = 215%Z -> refusal_b (sys_input segs ms x8) model (eff_ret (munmap_eff ms)) = false.
Proof.
  intros segs ms model x8 Hno. unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[munmap_errnos].
  change (errno_ret_in munmap_errnos (eff_ret (munmap_eff ms)) = false). unfold munmap_eff. reflexivity.
Qed.

Lemma munmap_errno_spurious : forall segs ms model x8 e,
  bv_unsigned x8 = 215%Z -> munmap_args_ok ms model -> In e munmap_errnos ->
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (mkEffect (errno_ret e) [] []).
Proof.
  intros segs ms model x8 e Hno Ha He. split; [exact (munmap_family_off segs ms x8 Hno)|]. split.
  - unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[munmap_errnos].
    change (errno_ret_in munmap_errnos (errno_ret e) = true). apply errno_ret_in_intro. exact He.
  - exists (munmap_eff ms), (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model), []. split.
    + exact (munmap_ok segs ms x8 model Hno Ha).
    + unfold refusal_b. rewrite in_sysno_sys_input, Hno. cbn -[munmap_errnos].
      change (errno_ret_in munmap_errnos (eff_ret (munmap_eff ms)) = false). unfold munmap_eff. reflexivity.
Qed.

Lemma mmap_grant_exists : forall ms model,
  mmap_args_ok ms -> mmap_refusable ms model = false ->
  (LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base
     + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= mmap_top (m_vmmaps model))%Z ->
  exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_MmapSim ()) [] "#%tEp%1p%2p%3p%4p%5p'2p'3g0000g0017g001mS10f1O1g003FS1!s-$`S12g004@f2f1O2g005[S13O3g006;S14g006WS15g0074S16g008;S!sw$99S18g009cg00:AS19Q!s%1g00:fS1:O1O1S1;O1S1<O1!s4%=O1S1>g00;KS1?f3g00<IS1@g00<hS1AO1O2O2O!tb%=GS1Bg00>>S1Cf2!sj$2f2Q10f4!uF$?5S1Dg00?PS1EQ!uQ$?iQ1>O1S1FQ1?f5Q1@Q!s|%g00@LS1GQ!tM$A2S1HO2S1IO3O1Q1DQ11Q!sZ/!s]&1S1JO2Q!s]+PS1Kg00AnS1LQ!uY%O2S1MO3!sj6JO1S1N!se'Q1K!v>$LQ!v,'O2S1O!s`8NO1S1P!tG-BSS1Q!t?%2S1RO3!sX3PO1S1SO2Q!uH$2O2!uh$C1S1T!sN$F!sW$!s:$KS1UQ1?f7Q1AO2f6f0Q17Q18!tr$!s=$!vR'S1V!wS$4g00D`S1WO3i201apB0120O2f0Q!w>$!t,$VQ!vk68Q!v^%!v?38Q!v7%O!s>5!um$!uX08Q!uP2!sY09!t1:9!t1:9!t179!t11Q!vT1Q!vO%;!vO%:!vO2;!vO,!vL%Q1WO3!vB/!t4';!ty:<!ty:<!ty7<!ty3!sW-=!so:=!so7=!so/!uh9?!uh%>!uh2?!uhL?!t_:@!t_7@!t_1!sU-A!sU7A!sU,!u49C!u4%B!u42C!u4LC!tE7D!tE,g00E@fEfC!t},2g00F_S1XQ1?fE!sQ$S1YO1!t2$!sK/GfS1Z!sK&NO2S1[!sK6HfS1\!sK&!u&+1Q13!t_&2g00I`S1]!sJ&!yt$[Q1YO3!sr$!|=12Q!te%F!te&^!t@3Q!t`%F!t`&_!sF5\!sF&!t[8Q!tV%F!tV&_Q1^!tV-!wj9H!wj%G!wj2H!wjG!uF'H!uF$!uC:I!uC&`!uC:I!uCAI!uC&`!s3&SO2!uJ0!t;1J!t;&a!t;:J!t;AJ!t;&a!s3&!t;/!v]9L!v]%K!v]2L!v]JZ!sS&N!v]7!u$$M!u$AM!u$&!s0$N!s0+!u/1!sx1N!sxAN!sx+N!sx+N!sx/!v#9P!v#%O!v#2P!#:k-b!v&@\Q1b!t_7Q!t_+Q!t_+Q!t_/g00JcQ1?fR!t;/cf1!ur$g00L0S1dQ1H!th-cO2O1S1eO2!#@E$LLS1fg00LjS1gQ1eg00MJS1hO2Q1H!vd+!sk2?fS!xV1S1i!sw$Q1fQ1gQ1iQ!sh+!vT9U!vT%T!vT2U!s}3j!vT6!t[%j!t?0!sj-V!sj1!tX/2!s%$!#5<+NBS1kf1f0O2!wE&!sB&f!s6%S1l!s6&!we%S1mO2pB1000S1n!sT$m!sG&0!sG$!tb&2Q1k!#F_$!s]&o!s[%Q1o!t1,3!tA&l!sy'g00N_!t\%f1n20010!s#$12!s-%0i212b2!v%$1i222b1!s2$2!uO'npB1121!s+$2f0g00O@S1pg00O^S1qQ1?fX!y`$fW!vP0X!w<3rO3O1S1sQ!sc$PkS1tQ1CfWO1Q1r!sI%ufU!}j0s!z~0u!v++!sG+pQ!tP%Y!tP%X!tP0Y!tP3v!#CW$!sy-pQ!tS%XO1Q1v!}y-!yu7[!yu%Z!yu2[!t53w!}K<!t}'[!t}%ZQ1w!ta<[O1!t50\!#5[1!tz,!v/0f0!sv0f!#5^$!yu'x!yo,W!tA-f1!s[&S1y!yk'y!zs,!sg+g00RAf0O1!ya;31b!ul$3S1z!t%$x!yN$3S1{f0!us&^!us%]!uT0^!uT23S1|f2!{`,|!u#&zQ!sp%!vA$_!vA2`!vA3S1}f!|M-}!#57&RcQ1Cf`!se2a!se1f0!xw1g00T>Q1FO1S1~g00T`S20Q1Cfa!sn2b!tU3g00V2Q1Ff0O2S21!y0,!y~1~Q!sv%b!sv2c!sv3Q!sj,!zh9d!zh%c!zh2d!so2!ze5!tW1d!tW2e!tW8g00VTQ1Cfe!sU2f!|#222f1f0O4!zm'!#6c$8Q1>f1O2S23!#6T-!#8n&2!~O'4Q15Q23Q2!#Or$WlS24!tD&!tY$!uv$g00XdS25g00Y^S26g00Z;!v?%O2S27g00Z[S28!s_+g00[US29!sp,3f1!#R@%22!#AT/!#4#+!u/-2O2S2:!u/8:!u/0:!v90g!v93;O2Q!uF%f!uF/Q25Q26Q27Q!u&%!sC$Q!t}%!sO%3f!#T?&2;!#CS1!y07i!y0%h!y02i!y0D!um14O2!uj7!sC%5O2S2<!ut0<!t<0j!ut3=!ut+i!ut?i!ut-!sO%3f5!ut'=!#FI4!tb-6O2S2>!tb0>!tb0k!tb3?!tb+j!tb?j!tb-!sO%3f6!tb'?!#FpCm!wV%l!wV2m!wVD!uR-8!ug+!uO$!s;%9O2!sx0n!uV3@!uV+m!uV?m!uV-!sO%3f9!uV'@!#G?2!tO-:!tO2o!tO3A!tO+n!tO?n!tO-!sO%3f:!tO'A!#GnAq!v}%p!v}2q!tZ3B!w$6!uB-<O2Q2B!t~+p!t~?q!t~-q!t~&=!#^r&!tR-r!#6K2!u?+!sK-s!sK1Q1fg00\KS2C!}E$!s4$eS2Dg00]?S2E!tX0t!tX-!s2$O3S2FQ1hQ1B!s:+S2Gf1f0O5Q2EQ2FQ16!u[&!sD&H!sD%O2i241g!v>$4S2I!v7&?O2S2Jg00^<S2KQ1Ff?Q1FQ2D!#6%5@O2S2L!#3=+S2M!yJ'hQ2L!}R0L!#8`$NQ2G!w-0Ff0!vi%!sF%O!vR&S2P!#7H+!s},6!s}/2NQ2HO2Q!sQ'O!#Fr$3g00^ZQ2JQ16O2g00_AS2QQ1d!s9/aS2R!s6'O2Q!sF&L!s6$Q2R!s1,!un7AO2S2S!un/T!un-S!un0S!#9G$U!wh&u!z#?u!xM-!sO%3fA!v<&!sl$V!v<+W!v<-T!v<-!tK,2U!xe&!tA'!sZ'!#3t&2S!v+'`=!u[6BO2S2X!u[/Y!u[-X!u[0Xf3O2S2Z!u[&v!t@%S2[!u^9v!u^-!sR%3fB!u^&3!|E+S2\O2S2]O!uq$^!ua$Y!ua-XO2S2_!ud'Z!ud&!tJ+`Q!sf%aO2S2bO2S2cg00`WS2d!ua,2X!#il&!s%2=!sm$!s$+S2eO!#;a,4Q2e!tO&fQ2]O2f=Q2dQ!s3$g00a2S2g!t0$!~W-w!#4P2h!xu&ff3Q2hO3S2ieS2jQ2ig00aLS2k!wP&CO2S2lQ2eO2S2m!uu$HQ2lO2S2n!s4'!sB$o!s4&!x2+EO2S2p!sD$!#PL&!#JV%2qQ2kf5!s_&r!s_%!#=~$sQ!so-f7!sI&t!sg3ug00b=S2vf6!sI&w!#k3&fQ2e!yJ&xO1S2!#K?$ff7Q15g00b^S2zQ2eg00c;S2{!t2&O2Q2tO2!#LI'2|g00cXS2}!tS+~!#Bh&eO2S30!x{'!tw$8!s<&!|l$dQ31!um0S32g00d?S33!sP+4!{l$!tx$2S35!st$!s7%gf9!sJ&6O2Q14Q36!sL$!st,7g00dfS38!sP+9Q2x!ut'{f:Q!yH+!sY':g00eLS3;!sC&S3<!sY,1gf;!s<$f;!sX,=Q2{!s=&S3>!sM&<!s6&?!t8$v!xX&LO2S3@!sA&AQ!w9'!sD&MO2S3B!}a$z!zy${Q3B!w;'1g!s3,!tJ,CQ2}!s>'S3DQ!w41!s~&NO2S3E!sJ&F!w?&F!w?2GQ33Q!sL+HQ!w01!sp&OO2S3I!sJ&J!w;&J!w;2KQ38Q!sL+L!w7/!sm&PO2S3M!wB5NQ3;Q!s?&S3O!w>/!s`&QO2S3P!s`%3P!s`,Q!vK$!s?%S3R!sZ0RO2S3S!sA&T!#=V$!s%+g00f2S3Ug00fRS3Vg00g>S3Wg00gjS3X!sI%hSS3Y!s1%i<!s_$!#vD'3Zg00i]S3[!s>$!uQ$\O3Q!sa$Q!s\$Q3ZQ!sE&JO2O3!s3'AO2S3]O3O3Q3W!sW'!sA%SO2!s7'\!s:'NO2O!#|J$jFS3^!sW1!#4c&Q3]O3S3_g00k2S3`!#9A$g00k^S3aQ3VO!#PH$l>S3b!s5$g00l^S3c!ss$c!u[%m<S3dQ1fO1f4!s;,ZS3eQ1ff4O2S3ff3Q!sJ&O4O4f1Q!sC%2O2S3gO4g00n8S3h!sH$g00nVS3ig00o:S3j!s;'oeS3kg010DS3lQ3lg010dS3mQ3iQ!sL&Q3kQ!sB$Q3mg011DS3n!sB;hS3o!sB:2LS3p!u>$137S3qQ1f!y$&rg013ZS3sQ!s<%!#3n$tO4g014AS3uO7O6g014aS3vQ3lO1Q!t49Q!t/'5CS3w!sq$:O2S3xQ3sg015fS3y!sG%6IS3z!w6$rQ!sP&!#}h$9!#~K%S3{!#Ep%!sE0!sB&|O2S3}O3O4Q!tl$8Q!tg+!vU8!t~@Q3tg016lS3~Q3x!sy&S40!sza}Q3sQ3t!su&!tnbQ3~!u~'!u{&2S41!ty+2Q!w^GQ!xW$7SS43!u^,O8!s$%g018:!sb,mO2S44g018\f0f2Q2gQ12Q1W!#D@&g019Nf0!#^f$WO3dg01::!yS%f1O3O4S45i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#g'$8i294__x!#GQ$9i2:4__x!#M<$:i2;4__x4!s4$;Q!#4{,Q2xg01:YS46!#b+&1Q1ff1!#9J'f4O2!#CC$!sG'd!u&%2S47!sT&4!#Ax%!s@$4!#83$!s`%!#?A-!s+2128!s+$9!s+$:!s+$;f0f2f1fE!#7/%TO2S48f7fKfOfcO8i2<7__arith!uz$<i2=2r0!s2$=i2>2q!s2%>i2?3H12!s3$?i2@3H11!s3$@i2A3H1!sM%Ai2B2H9!s2$Bi2C2H8!s2$Ci2D1r!s1$Di2E1q!s1$Ei2F2H7!s2$Fi2G2H6!s2$Gi2H2H5!s2$Hi2I2H!t+%Ii2J1H!s1$Ji2K6__sat!sM%Ki2L!s6%!si%Li2M5heq_n!s5$MQ2dQ2[Q2\Q2jQ2iQ2mQ2qQ2rQ2uQ2wQ2|Q2~Q32Q34Q37Q39Q3:Q3<Q3=Q!#?5$!#?'$3AQ3CQ3DQ3GQ3HQ3KQ3LQ3NQ3OQ3QQ!#;:$!#:}3Q3UQ3VQ!#8|+\Q3_O3Q3`O2Q!#8^'Q!#8Y%Q!#8T,Q3ff2!#80+!#8-'3O2O4Q!#7~%!~/Yx!~/-;O2S49!#3-I!#4Db!#3P-9!#3P':!#4TgyQ1fQ49Q4:O3Q43Q!#4O'!#4LIy!v9&!sf4!#4R&Q44Q4!z/%!s+%!z'%7!#37$!#3/$!#3#$!~w61df0f3O2Q47!~7&3!~7%15f6!~s$5!s6+4f5O2f6!~MWQ16!#Pk$p+01IO1O1fEQ48fBfKfcp+01FO!}J%<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!}G%I!s+$J!s+$K!s+$L!s+$Mf4O!s$$Q2^eO3i2N3Hlt!v=$Nf0O1Q2R!#Sf+1;6Q2^Q2c!}e$YQ2b!#P=%_Q2a!}p'kQ2l!#Ss$!#O;'1hO2S4;!#HC+2p!s:$!v^1!#O-$!s`%sQ!sU-f7!sh&<!sW3vf6!#U-%!#Nn&1h!#Nn$4=O1S4>!#Nn,Q2zQ1hQ2{!su&O2Q4<!#85,2}!s?&!#cG&!tA$?!#NY1!s<%@!sL%4@!u=0Q33!sH&!si$!tX$2S4A!#JD%1h!#NN$!si%B!yc%4B!#J9/Q38!sH&Q4=!#NC-!#Wd'!sN';!s;'!sN+1gf;!s9$!#N8+!#N5$!sb%!#N2%!s3'2vQ3!u5%Q!vE'Q!#Mp'!vF$!s5$h!#Mp,!s3%!vO-!s;'Q!vE1Q3E!u[&C!vF&C!vF3!sI'Q!v<1Q3I!s`&D!v=&D!v=3!sI'!v>/Q3M!v?6!s<+!v@-Q3P!s:%!#M0+!#M,%!vC,Q3S!s4,!#8p$!#8T$!#8R2gf1!#8L+!#8>_4:g01;P!#BT+!#5hIxQ43Q!#7D'!#5WH!uJ&2R!$+6&4f1f!}A/!#4g'f0Q48Q16fBO3!sn$!#4A~!#4A,Q2dQ2`Q2\f5!#4L&O3i2O3Hge!u:$Of0O1i2P1si2Q1ln200112P01021112Q11124!sr$P!#kT&JO2g01<7Q!#g@$O6Q2DQ!#hc1s!#`\,!s2$O3S4E!#hc+!s:$f0Q2J!#ha$4E!#ha+!sB/O2eO4Q1T!w,$I!tG%i!#i-%g01>5S4Fg01>jS4G!#j$%1?fu!#l~$1fOfNf0O7!sg&1fg01?aS4H!#d1%Q4FQ4G!#e9%1?fv!s^%2f0O5!#m:&!sb+Q!s]%v!s]+v!s]'w!s]%3!s],!#ne8x!sN%wf0f4!#nH5!t0'x!t0+x!t0'y!s`%5f0O5g01@aQ1Cfy!sN+y!sN'z!sN%6f1fTfSf0O8!#fC-f!$4?/DQ47!#f,'f1f6!#o_'!su$O!#h^9y!xH-!sO%3Q2O!#f#%6O2S4IO!#|<:f!#yE6f!#u,-f2f7!tV+z!tV?z!tV-z!tV'V!tV&7!#{jE}!vJ%|f0f9!#{P<f4!u%75!u%/5f:!u%+}!u%?}!u%-!sO%3!t~&!sv$!s0$:O2S4JO!#{%5!wg$!tC+6f!$#2+~!tC?~!tC-!sO%3Q4I!t<&;!#zXBp+01B!vG$p+01Af0f=!#zD9f8O2S4K!tp,9f>!tp'!sl$!ts>!sF+!tv%!sU,!v>'9!v>+>!#z&6f:f?!t:/C!t:BC!t:1C!v5'J!t3&?O2S4LO!#yi=p+01F!v6+Ef0fA!#yR9f<fA!tj/E!tjBF!tj1F!u~0=!u~+B!u~+g01B1!sT&G!sc$1d!t=,!s8$g01CBO2Q2K!#5Z$D;!u\&!{J$1Q1ff0f@O3i2R1z!u7$Rg01Da!sL$Q!#nu3p+01I!#nx14M!uJ&ffDQ4MO3S4NeQ4NQ2kQ4!#CP&4Q1HQ48O2!#Ei-!#T]%VO2!#@h/!s+%g01EM!#qE&!#]#$4O!s6$=O1S4PO!#E9&4O!t/,!s<+g01F5Q4O!s9$S4Q!#Fr1!sU&OO2S4Rg01FRS4Sg01Fn!sZ%f!$6>$000i2S2H!$[H$SQ4RQ4S!sc'!sz/12SQ2kfH!ud-fH!uc1fJ!#Bs%T!#I#4D!s^/D!s^2F!s^&U!#I-4!#D,&!#Hp&F!#Hp/!s_%O2Q4U!#Hp0!s?%!#EF1fG!t6&!wU$dQ4V!w[0Q33!sH&!#ED1!uk&S4W!u8%4W!#HZ3!v5&!#HZ-I!#6Z+!#EA'f!#Ej24TfJ!#HS-!v`%!#7D%K!s3+2vfQ!v#2R!v#0R!v#'1g!s2+!v-/R!v-8!#F>$S4X!v-&X!v-4S!v-8T!s^&Y!v-&Y!v-4T!v-5U!v-7U!sN21gf!w[%fV!v5/V!v5/W!v5-!|n&gO2!v=1!s>&!tt$Z!#Ks/4Z!vI,!s3,!#Ks-!s;&!#Ks2!sx%iO2S4[!uv&\!vV&\!vV3Q!sI&!#K}2!sj%jO2S4]!sj&^!vb&^!#L/3!sI&!#L//!sg%kO2S4_!vn6Q!s<'!#L9-!sZ%lO2S4`!sD&`!#LC-!s<'!sT/m!vo'1fp-0!s%2Q1f!s%?!#^f2!#pd'@Q1SO1S4a!#pl$!sD-4aO2Q3_!#qv$`O2S4b!sm&!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/y!#qo&!s$~!s$~!s$~!s$~!#u{8!s+%eQ1ff6O2f:!s2&9O2O4f:Q3f!#v9$!sS47O2f3!s2&:!sS$2!sF08O2f5!$0/-!#e[E!#teV!$&5&!$,G$S4cQ3~!$'?+S4d!#f'&g01GRS4e!#f~U!sz%}!sz&g01H6S4f!sX7f<O6!$-OG!#xL[4c!uQ+g!t4+!uL:!tr:=O6!$-|D!t8-!uG{4c!$03/S4h!#jwI!xb$3{O2S4iQ3s!#ya-!tvZ!tIQ1LQ3|!z,%j!u90!tN]d!x:C!z`F4i!#n^&!xg:>!z[`!z-\?!z-C4i!z-ln!xM:O6S4k!xRI41!xB$!$$^$z!v}&4jO3Q4i!$9jN!z$j1;!z$%l!td$x!tN~!tN79!{P+m!{P~!{PTl!{PB@!{P~!{P>A!{PDl!{Pk!{4K3x!{47mO3Q4l!$Axk!yB%<O2S4nQ3~g01HZ!s?$q!t?$OO2Q1>O3S4o!w~'!t=`!$31'1!$31%n!s}J!$6>a!}:&!$C\w!%FE+!t+g!#;^$!txL!$Dq,!}KW3tQ!$E'-!zOE~Q!xx+!$8-+!s$A!$8LRi2T4__x!#|+$Ti2U4__x6!s4$Ui2V4__x!sb%Vi2W4__x!sj%Wi2X4__x!sr%Xi2Y5__x10!s5$Yi2Z4__p!$Ez$Zi2[4__p!$Ez$[i2\4__p!#qd$\i2]4__p!$Ez$]i2^4__p!t[%^i2_4__p!t[%_!#`xS1df7Q1HO!#wn%f8f4O2f;!#cK'4KQ1Df=Q1df5f9!#cd,!#i9$9!#yo%!s3$5f4!#bs'!s8%:!sE/=!s3$S4p!sI'df;!tI/<f7O2fA!t0,dQ1Hf!$w$$fC!tk%=!tP-4pQ!$Hh18!#gM$f>f@O2!t|$!t]1>!t]/>f8!sE2?!sE/A!#em-1df@!ty/A!t/$H!ty2A!ty%J!sH%B!vK4B!t-%!u'2<!u'&CfDO2!#v6$!tD,AQ4QO!$?1&=f>!sH%!t>&>O!#u%&E!u0&d!#qQ&!s=%C!s=/!%FN&4!s3+dfC!t,$!#qi0!s+~!s+1!$A+7!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!#z}%H!#{r$qQ14!xM%!#tn&8!s0$f8!s:/1!s:%1!s:$f9f@Q1hf?!#zJ+d!#z\$8Q1>foO2f1f8f`f[f5f6f:f;f<f=f>fAfBfCfDfEfLfNfRfVfff}f~OSpB!$NT$`2r!$N-$`i2a2q!s2%ai2b3H1!$MX$bi2c3H1!#4C$ci2d3H1!#4V$di2e3H1!$4`$ei2f3H1!$6o$!$Rx$!$6o}i2g!$NU$!tr%gi2h!s6%!$EZ$hi2i!s6%!$PB$i!s+$MQ1DQ4qQ1df?g01I=Q1>!#}&$eO3!#}G%4LO2S4rg01IfQ!$6r'!#ob$4rf?O3Q2C!$$q8K!$a,$4sp+01Jf0fF!$$t/!$#r%@O2S4tg01J!s^'J!s^&u!#~i$4tfEfcfbg01L!%:D%g01LKS4v!$HL+!$4:$!s3&O1S4wQ4ufEQ4tO5!$&g$4H!sT&J!sT/J!sT%xQ4sfF!$$2&!tf$!tQ$yO2O5!{z%!sg,!t=$!t-&!vC&tO2S4zO5!uy&!th+!t:$!t'&4y!tY&!sv%g01MS!sx64tfcfbO7!$&N$f@Q!$7A&!sv2!$8>'Rf?Q4zf0O6O4g01N_S4{!wT$!vk'NO2!wd-qf0!wV%F!$+1%!sk$3fZQ1Ofy!xJ&2Q1qQ1O!tj$fE!$-J&!$[b%!%:L'g01O;Q1OO1S4|!%=2$4}dQ4}Q4{!u}$|!sV$!sv%2!%=j&g01P@S4~Q15g01P]S5!t_$LO1fHO2g01Q[S5!$,j&L!#A_$n!%=^&20000!u,/1Q13f0!u,+!s}$Q!sx%KO1fGO2Q!ss+K!$/d&WO3!#<P&!%?|&4~!$A}&!sC$4!%FD$!wq%S5!$B<%0!up'Q4~!%Fe&WO3S5!#8c&5!sa$3!$Be+g01RR!%FY@j1m!uB$ji2k1n!s1$k!tl&52pB112j!s+$kf0!uR,MO1fI!uR/MO1O1!$,J$!$ZU$l2Hb!s2$li2m3Hn!$[\$m!s9%O8O4i2n2Hu!s6$ni2o4Hto!$`=$oi2p2_H!tX$pi2q3Hhi!s3$q!u?%n201!u=+!s/&!sF$Ji2r4Hpos!s4$r!sTEs3Hal!s3$s!sS?2120i2t3Hp!sS%ti2u2a!$32$u!s_%i2v1x!v~0112v!v~$w1e!si$wi2x3Hex!s3$!s+%ki2y2H!#C@$yi2z2H!ym%z!t\21!u15{2H!#D<${!sRE|2H!#Dv$|!sR?!u\%}2Hf!sR$}i2~2a!sj%~!s^7!uV%!uQ&302HgpB213!s8%!#8k$l!s2'0!s>$012l!sp+0!tP3i312H!y<$3!#;<$Ji324Hn!wh%32i332H!z^$33!sl=!u>&343_!uk%34i352H!sk%5!s_?!vK$363_H!s3$36!sSC!s+$p!vrD373_!ws%37!t`%!tTE86Hflag!{0$38!xQC!t}21!t}^Ji394Htub!sz$9!s+$!yS%Si3:5mode!vi%:i3;2m!to%;o").
Qed.

(* [comment removed for export] *)
Lemma mmap_errno_spurious : forall segs ms model x8 a0 e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  grant_ok (ms_gpr ms 0) model a0 (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  In e mmap_errnos ->
  spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (mkEffect (errno_ret e) [] []).
Proof.
  intros segs ms model x8 a0 e Hno Ha Hdecl Ha0 He. split; [exact (mmap_family_off segs ms x8 Hno)|]. split.
  - exact (mmap_errno_refusal segs ms model x8 e Hno He).
  - exists (mkEffect a0 [] [(a0, page_round_up (ms_gpr ms 1))]),
      (mmap_model a0 (page_round_up (ms_gpr ms 1)) model), []. split.
    + apply mmap_succ_ok; assumption.
    + exact (mmap_grant_not_refusal segs ms model x8 a0 Hno Ha0).
Qed.

(* [comment removed for export] *)
Lemma mmap_refusable_no_grant : forall ms model a,
  mmap_args_ok ms -> mmap_refusable ms model = true ->
  grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false.
Proof.
  intros ms model a Ha Hr. destruct (grant_ok _ _ _ _) eqn:Hg; [|reflexivity]. exfalso.
  pose proof Ha as (_ & _ & Hflags & _ & _).
  destruct (grant_ok_unpack _ _ _ _ Hg) as (H1 & H2 & H3 & H4 & H5).
  unfold mmap_refusable, mmap_grant_refusable in Hr. rewrite Hflags in Hr.
  unfold mmap_noreserve_backed_ok in Hr.
  assert (Hnr : mmap_noreserve_b (Z_to_bv 64 34) = false) by (vm_compute; reflexivity).
  rewrite Hnr, (proj2 (Z.leb_le _ _) H5) in Hr.
  rewrite (vm_gap_available_complete (m_vmmaps model) _ a) in Hr; [discriminate Hr| | assumption..].
  apply page_round_up_Z_nonneg; pose proof (u64_range (ms_gpr ms 1)); lia.
Qed.

Lemma mmap_errno_not_spurious : forall segs ms model x8 e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms -> mmap_refusable ms model = true ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (mkEffect (errno_ret e) [] []).
Proof.
  intros segs ms model x8 e Hno Ha Hr (_ & _ & (eff' & m' & evs' & Hspec' & Hnr')).
  destruct (mmap_ok_inv segs ms x8 model eff' m' evs' Hno Ha Hspec') as (_ & [(e' & He' & -> & _) | (a & Hg & -> & _)]).
  - cbn [eff_ret] in Hnr'. rewrite (mmap_errno_refusal segs ms model x8 e' Hno He') in Hnr'. discriminate Hnr'.
  - rewrite (mmap_refusable_no_grant ms model a Ha Hr) in Hg. discriminate Hg.
Qed.

(* [comment removed for export] *)
Lemma mmap_errno_refusable : forall segs ms model x8 e,
  bv_unsigned x8 = 222%Z -> mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base
     + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= mmap_top (m_vmmaps model))%Z ->
  In e mmap_errnos ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model (mkEffect (errno_ret e) [] []) ->
  In e (mmap_errnos_when (mmap_refusable ms model)).
Proof.
  intros segs ms model x8 e Hno Ha Hdecl Htub He Hns.
  destruct (mmap_refusable ms model) eqn:R; [exact He|].
  exfalso. destruct (mmap_grant_exists ms model Ha R Htub) as (a0 & Ha0).
  exact (Hns (mmap_errno_spurious segs ms model x8 a0 e Hno Ha Hdecl Ha0 He)).
Qed.

(* [comment removed for export] *)
Lemma mmap_ok_inv_grant : forall segs ms x8 model eff model' evs,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base
     + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= mmap_top (m_vmmaps model))%Z ->
  mmap_refusable ms model = false ->
  ~ spurious_refusal_cfg alloc_forced_cfg (sys_input segs ms x8) model eff ->
  syscall_spec (sys_input segs ms x8) model (Ok eff model' evs) ->
  evs = [] /\
  exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true
      /\ eff = mkEffect a [] [(a, page_round_up (ms_gpr ms 1))]
      /\ model' = mmap_model a (page_round_up (ms_gpr ms 1)) model.
Proof.
  intros segs ms x8 model eff model' evs Hno Ha Hdecl Htub Hnr Hns Hspec.
  destruct (mmap_ok_inv segs ms x8 model eff model' evs Hno Ha Hspec) as [-> [(e & He & -> & _) | H]].
  - exfalso. destruct (mmap_grant_exists ms model Ha Hnr Htub) as (a0 & Ha0).
    exact (Hns (mmap_errno_spurious segs ms model x8 a0 e Hno Ha Hdecl Ha0 He)).
  - split; [reflexivity | exact H].
Qed.

Lemma mmap_no_unmodeled : forall segs ms x8 model,
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  ~ syscall_spec (sys_input segs ms x8) model Unmodeled.
Proof.
  intros segs ms x8 model Hno Ha Hdecl Hspec.
  destruct (mmap_args_ok_gates ms Ha) as [Hoff [Hanon [Hl Hmb]]].
  apply (proj1 (syscall_spec_mmap _ _ _ _ _ Hno)) in Hspec.
  apply (check_mmap_complete_unmodeled _ _ _ _ _ _ _ _ (mkEffect (Z_to_bv 64 0) [] []))
    in Hspec.
  unfold check_mmap in Hspec. cbv beta in Hspec.
  rewrite Hoff, Hanon, Hl, Hmb in Hspec. cbn [negb] in Hspec.
  rewrite Hdecl in Hspec.
  cbv beta iota zeta in Hspec.
  match type of Hspec with
  | (if errno_ret_in ?es ?r then _ else _) = _ =>
      assert (E : errno_ret_in es r = false)
        by (apply errno_ret_in_below; [reflexivity | vm_compute; discriminate]);
      rewrite E in Hspec; cbv beta iota in Hspec
  end.
  match type of Hspec with (if ?b then _ else _) = _ => destruct b end;
    discriminate.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma adv_mmap_grant : forall regs pc sv mem rom a n,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := sv;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
    (mkEffect a [] [(a, n)]))
  = mkst (regupd regs 10 a) (v_addi pc 4) (zfill a n mem) rom.
Proof.
  intros regs pc sv mem rom a n.
  assert (Hm : apply_zeros (apply_unmaps mem []) [(a, n)] = zfill a n mem).
  { cbn [apply_unmaps]. unfold zfill. exact (apply_zeros_one mem a n). }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies
       apply_writes apply_copies].
  unfold mkst, regupd.
  rewrite b_npc4, Hm. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition unfill (a n : word) (m : word -> option byte) : word -> option byte :=
  fun x => if Z.leb (bv_unsigned a) (bv_unsigned x)
              && Z.ltb (bv_unsigned x) (bv_unsigned a + bv_unsigned n)
           then None else m x.

Lemma unfill_out : forall a n m (x : word),
  (bv_unsigned x < bv_unsigned a \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  unfill a n m x = m x.
Proof.
  intros a n m x Hx. unfold unfill.
  destruct Hx as [Hx | Hx].
  - rewrite (proj2 (Z.leb_gt (bv_unsigned a) (bv_unsigned x))) by lia. reflexivity.
  - rewrite (proj2 (Z.ltb_ge (bv_unsigned x) (bv_unsigned a + bv_unsigned n))) by lia.
    rewrite andb_false_r. reflexivity.
Qed.

Lemma rdn_unfill_out : forall segs a n m (x : word) k,
  (bv_unsigned x + Z.of_nat k <= 2 ^ 64)%Z ->
  (bv_unsigned x + Z.of_nat k <= bv_unsigned a
   \/ bv_unsigned a + bv_unsigned n <= bv_unsigned x)%Z ->
  rdn segs (unfill a n m) x k = rdn segs m x k.
Proof.
  intros segs a n m x k Hnw Hd. apply rdn_ext; [exact Hnw|].
  intros y Hy. apply unfill_out. lia.
Qed.

(* [comment removed for export] *)
Lemma adv_munmap : forall regs pc sv mem rom a n,
  advance_past_svc (apply_effect
    {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc; ms_svc_pending := sv;
       ms_resv := None; ms_fcsr := fp_csr; ms_mem := mem; ms_rom := rom |}
    (mkEffectU (Z_to_bv 64 0) [] [] [(a, n)] [] []))
  = mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) (unfill a n mem) rom.
Proof.
  intros regs pc sv mem rom a n.
  assert (Hm : apply_writes (apply_zeros (apply_unmaps mem [(a, n)]) []) []
               = unfill a n mem).
  { cbn [apply_writes apply_zeros].
    apply functional_extensionality. intro x.
    unfold apply_unmaps, zeros_cover, unfill. cbn [existsb fst snd].
    rewrite orb_false_r. reflexivity. }
  unfold apply_effect, advance_past_svc, RiscvSemantics.set_reg, ms_pc.
  rewrite bv_eqb_neq by (intro Hc; apply bv_eq in Hc; cbv in Hc; discriminate).
  cbv beta iota zeta.
  cbn [ms_regs ms_pc_val ms_svc_pending ms_resv ms_mem ms_rom
       eff_ret eff_writes eff_zeros eff_unmaps eff_copies apply_copies].
  unfold mkst, regupd.
  rewrite b_npc4, Hm. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section WithSegs.
Variable segs : list Segment.

Inductive twm : machine_state -> Model -> list (list byte) -> word -> Prop :=
| twm_exit : forall ms model x8,
    ms_svc_pending ms = Some x8 ->
    is_exit_no x8 ->
    twm ms model [] (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
| twm_write : forall ms model buf bufs code,
    (1 <= length buf)%nat ->
    twm_pend ms model buf bufs code ->
    twm ms model (buf :: bufs) code
| twm_munmap : forall ms model x8 bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 215%Z ->
    munmap_args_ok ms model ->
    (forall e, In e munmap_errnos ->
       twm (advance_past_svc (set_gpr0 ms (errno_ret e))) model bufs code) ->
    twm (advance_past_svc (apply_effect ms (munmap_eff ms)))
        (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) bufs code ->
    twm ms model bufs code
| twm_step : forall ms ms' model bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    twm ms' model bufs code ->
    twm ms model bufs code
(* [comment removed for export] *)
with twm_pend : machine_state -> Model -> list byte -> list (list byte) -> word -> Prop :=
| twmp_write : forall ms model x8 rest bufs code,
    ms_svc_pending ms = Some x8 ->
    bv_unsigned x8 = 64%Z ->
    ms_gpr ms 0 = Z_to_bv 64 1 ->
    ms_read_bytes ms (ms_gpr ms 1) (ms_gpr ms 2) = Some rest ->
    (* [comment removed for export] *)
    access_okb (ms_gpr ms 1) (bv_unsigned (ms_gpr ms 2)) = true ->
    (1 <= length rest)%nat ->
    (forall n, (1 <= n)%nat -> (n <= length rest)%nat ->
       twm_tail (advance_past_svc (set_gpr0 ms (len_word (firstn n rest)))) model
         (skipn n rest) bufs code) ->
    twm_pend ms model rest bufs code
with twm_tail : machine_state -> Model -> list byte -> list (list byte) -> word -> Prop :=
| twmt_done : forall ms model bufs code,
    twm ms model bufs code ->
    twm_tail ms model [] bufs code
| twmt_more : forall ms model rest bufs code,
    (1 <= length rest)%nat ->
    twm_pend ms model rest bufs code ->
    twm_tail ms model rest bufs code
| twmt_step : forall ms ms' model rest bufs code,
    ms_svc_pending ms = None ->
    RiscvSemantics.step segs ms = MachineOk ms' ->
    twm_tail ms' model rest bufs code ->
    twm_tail ms model rest bufs code.

Scheme twm_min := Minimality for twm Sort Prop
  with twm_pend_min := Minimality for twm_pend Sort Prop
  with twm_tail_min := Minimality for twm_tail Sort Prop.
Combined Scheme twm_mutind from twm_min, twm_pend_min, twm_tail_min.

Lemma msteps_twm : forall ms ms' model bufs code,
  msteps segs ms ms' -> twm ms' model bufs code -> twm ms model bufs code.
Proof.
  intros ms ms' model bufs code H; induction H; [auto|].
  intro Hw. eapply twm_step; eauto.
Qed.

Lemma msteps_twm_tail : forall ms ms' model rest bufs code,
  msteps segs ms ms' -> twm_tail ms' model rest bufs code ->
  twm_tail ms model rest bufs code.
Proof.
  intros ms ms' model rest bufs code H; induction H; [auto|].
  intro Hw. eapply twmt_step; eauto.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma twm_write_ret : forall regs pc mem rom model buf bufs code,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = Z_to_bv 64 1 ->
  ms_read_bytes {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                   ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                   ms_mem := mem; ms_rom := rom |}
    (reg_get regs 11) (reg_get regs 12) = Some buf ->
  access_okb (reg_get regs 11) (bv_unsigned (reg_get regs 12)) = true ->
  (1 <= length buf)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length buf)%nat ->
     twm_tail (mkst (regupd regs 10 (len_word (firstn n buf))) (v_addi pc 4) mem rom)
       model (skipn n buf) bufs code) ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model (buf :: bufs) code.
Proof.
  intros regs pc mem rom model buf bufs code H17 H10 Hr Hok Hnb Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  assert (E12 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg)) by (apply bv_eq; reflexivity).
  apply twm_write; [exact Hnb|].
  eapply twmp_write.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E10. exact H10.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hr.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hok.
  - exact Hnb.
  - intros n Hn1 Hn2. rewrite adv_set. exact (Hcont n Hn1 Hn2).
Qed.

(* [comment removed for export] *)
Lemma twm_tail_write_rec : forall regs pc mem rom model rest bufs code,
  bv_unsigned (getr regs 17) = 64%Z ->
  reg_get regs 10 = Z_to_bv 64 1 ->
  ms_read_bytes {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                   ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                   ms_mem := mem; ms_rom := rom |}
    (reg_get regs 11) (reg_get regs 12) = Some rest ->
  access_okb (reg_get regs 11) (bv_unsigned (reg_get regs 12)) = true ->
  (1 <= length rest)%nat ->
  (forall n, (1 <= n)%nat -> (n <= length rest)%nat ->
     twm_tail (mkst (regupd regs 10 (len_word (firstn n rest))) (v_addi pc 4) mem rom)
       model (skipn n rest) bufs code) ->
  twm_tail {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
              ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
              ms_mem := mem; ms_rom := rom |}
    model rest bufs code.
Proof.
  intros regs pc mem rom model rest bufs code H17 H10 Hr Hok Hnb Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  assert (E12 : Z_to_bv 5 (10 + Z.of_nat 2) = (12 : reg)) by (apply bv_eq; reflexivity).
  apply twmt_more; [exact Hnb|].
  eapply twmp_write.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E10. exact H10.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hr.
  - unfold ms_gpr. cbn [ms_regs]. rewrite E11, E12. exact Hok.
  - exact Hnb.
  - intros n Hn1 Hn2. rewrite adv_set. exact (Hcont n Hn1 Hn2).
Qed.

(* [comment removed for export] *)
Lemma twm_munmap_rec : forall regs pc mem rom model bufs code (a nlen : word),
  bv_unsigned (getr regs 17) = 215%Z ->
  reg_get regs 10 = a ->
  reg_get regs 11 = nlen ->
  (bv_unsigned a mod page_size = 0)%Z ->
  nlen <> Z_to_bv 64 0 ->
  (bv_unsigned a + page_round_up_Z (bv_unsigned nlen) <= TASK_SIZE)%Z ->
  map_has (vm_maps (m_vmmaps model)) a (page_round_up nlen) = true ->
  (forall e, In e munmap_errnos ->
     twm (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom)
         model bufs code) ->
  twm (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4)
            (unfill a (page_round_up nlen) mem) rom)
      (munmap_model a (page_round_up nlen) model) bufs code ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model bufs code.
Proof.
  intros regs pc mem rom model bufs code a nlen H17 Ha Hn Hal Hlen Hnw Hhas Hfail Hcont.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (E11 : Z_to_bv 5 (10 + Z.of_nat 1) = (11 : reg)) by (apply bv_eq; reflexivity).
  eapply twm_munmap.
  - cbn [ms_svc_pending]. reflexivity.
  - exact H17.
  - unfold munmap_args_ok, ms_gpr. cbn [ms_regs].
    rewrite E10, E11, Ha, Hn. auto.
  - intros e He. rewrite adv_set. exact (Hfail e He).
  - unfold munmap_eff, ms_gpr. cbn [ms_regs].
    rewrite E10, E11, Ha, Hn.
    rewrite adv_munmap. exact Hcont.
Qed.

(* [comment removed for export] *)
Lemma twm_exit_coden : forall regs pc mem rom model (c : word),
  bv_unsigned (getr regs 17) = 93%Z ->
  reg_get regs 10 = c -> (bv_unsigned c < 256)%Z ->
  twm {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
         ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
         ms_mem := mem; ms_rom := rom |}
      model [] c.
Proof.
  intros regs pc mem rom model c H17 H10 Hc.
  assert (E10 : Z_to_bv 5 (10 + Z.of_nat 0) = (10 : reg)) by (apply bv_eq; reflexivity).
  assert (Hg : bv_and (ms_gpr {| ms_regs := regs; ms_fregs := fp_regs; ms_pc_val := pc;
                                 ms_svc_pending := Some (getr regs 17); ms_resv := None; ms_fcsr := fp_csr;
                                 ms_mem := mem; ms_rom := rom |} 0)
                      (Z_to_bv 64 255) = c).
  { unfold ms_gpr. cbn [ms_regs]. rewrite E10, H10.
    apply land_255_small. exact Hc. }
  rewrite <- Hg.
  eapply twm_exit.
  - cbn [ms_svc_pending]. reflexivity.
  - left. exact H17.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sstep_munmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\
  ((exists e, In e munmap_errnos /\
      st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model)) \/
   st = SNext (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                     (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model))).
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hss.
  inversion Hss; subst; try congruence.
  - (* [comment removed for export] *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (-> & ->)].
    + left. exists e.
      match goal with
      | Hmat : materialize_model_accesses model _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat;
        inversion Hmat; subst
      end.
      split; [assumption |].
      rewrite apply_effect_no_write. reflexivity.
    + right.
      match goal with
      | Hmat : materialize_model_accesses
          (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      reflexivity.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & -> & ->) | (-> & ->)];
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite Hh in H6
      | rewrite munmap_model_halted, Hh in H6 ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6
      | rewrite m_killed_of_m_halted_none in H6;
        [| rewrite munmap_model_halted; exact Hh] ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (munmap_no_unmodeled segs ms x8 model Hno Hargs H3)
    end.
Qed.

(*                                                                                                                
   so only the unmap remains; the other cases are sstep_munmap_inv's own *)
Lemma sstep_cfg_munmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 215%Z ->
  munmap_args_ok ms model ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs st ->
  evs = [] /\
  st = SNext (mkCfg (advance_past_svc (apply_effect ms (munmap_eff ms)))
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)).
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hss.
  inversion Hss; subst; try congruence.
  - match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hn : ~ spurious_refusal_cfg _ _ _ _ |- _ =>
      assert (Hx : x = x8) by congruence; subst x; rename Hn into Hns;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (-> & ->)].
    + exfalso. exact (Hns (munmap_errno_spurious segs ms model x8 e Hno Hargs HIn)).
    + match goal with
      | Hmat : materialize_model_accesses
          (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      reflexivity.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & -> & ->) | (-> & ->)];
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (munmap_model_no_lazy _ _ _ Hlazy)) in Hmat ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite Hh in H6
      | rewrite munmap_model_halted, Hh in H6 ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (munmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & _ & ->) | (_ & ->)];
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6
      | rewrite m_killed_of_m_halted_none in H6;
        [| rewrite munmap_model_halted; exact Hh] ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (munmap_no_unmodeled segs ms x8 model Hno Hargs H3)
    end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition twm_post (bufs : list (list byte)) (code : word) (fs : Fs.Fs) : post :=
  fun tr o => tr = wevents bufs ++ [ExitEv code (Fs.fs_observe fs)] /\ exits_with code tr o.

Definition twm_rest_post (rest : list byte) (bufs : list (list byte)) (code : word)
    (fs : Fs.Fs) : post :=
  fun tr o => tr = map (WriteEv (Z_to_bv 64 1)) rest ++ wevents bufs ++ [ExitEv code (Fs.fs_observe fs)]
              /\ exits_with code tr o.

Lemma twm_exec_mut :
  (forall ms model bufs code, twm ms model bufs code ->
     bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)))
  /\ (forall ms model rest bufs code, twm_pend ms model rest bufs code ->
     buf_modeled rest -> bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))
  /\ (forall ms model rest bufs code, twm_tail ms model rest bufs code ->
     buf_modeled rest -> bufs_modeled bufs ->
     m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
     OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model))).
Proof.
  apply (twm_mutind
    (fun ms model bufs code =>
       bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)))
    (fun ms model rest bufs code =>
       buf_modeled rest -> bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))
    (fun ms model rest bufs code =>
       buf_modeled rest -> bufs_modeled bufs ->
       m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
       OmniRun.exec segs (mkCfg ms model) (twm_rest_post rest bufs code (m_fs model)))).
  - (* [comment removed for export] *)
    intros ms model x8 Hsvc Hx8 Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _
             [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))]
             (mkCfg ms (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model))).
    + replace [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) (Fs.fs_observe (m_fs model))]
        with ([] ++ [ExitEv (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))
                       (Fs.fs_observe (m_fs (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model)))])
        by (cbn; reflexivity).
      apply (sstep_exit segs ms model x8 (mkEffect (Z_to_bv 64 0) [] [])
               (with_halted (bv_and (ms_gpr ms 0) (Z_to_bv 64 255)) model) []
               (bv_and (ms_gpr ms 0) (Z_to_bv 64 255))).
      * exact Hh.
      * exact Hsvc.
      * apply (exit_dispatch_ok (sys_input segs ms x8) model).
        rewrite in_sysno_sys_input. exact Hx8.
      * cbn. reflexivity.
      * apply m_killed_with_halted.
    + intros evs st Hss. exact (sstep_exit_inv segs ms model x8 evs st Hh Hsvc Hx8 Hss).
    + apply exec_halt.
      * cbn. rewrite m_halted_with_halted. discriminate.
      * unfold twm_post. cbn beta. rewrite app_nil_r. cbn [wevents app]. split; [reflexivity |].
        cbn [exits_with cfg_model]. split;
          [ rewrite m_halted_with_halted; reflexivity
          | apply m_killed_with_halted ].
  - (* [comment removed for export] *)
    intros ms model buf bufs code Hnb Hp IH Hbm Hh Hlazy Hfd.
    apply Forall_cons_iff in Hbm as [Hb Hbs].
    eapply exec_conseq; [exact (IH Hb Hbs Hh Hlazy Hfd) |].
    intros tr o (Heq & Hx). split; [| exact Hx].
    rewrite Heq. cbn [wevents]. rewrite <- app_assoc. reflexivity.
  - (* [comment removed for export] *)
    intros ms model x8 bufs code Hsvc Hno Hargs Hfail IHfail Hcut IH Hbm Hh Hlazy Hfd.
    assert (Hh' : m_halted
                    (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) = None)
      by (rewrite munmap_model_halted; exact Hh).
    assert (Hfd' : fd1chan
                     (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model))
      by (apply munmap_model_fd1chan; exact Hfd).
    apply exec_step; [exact Hh | | |].
    + eexists; eexists.
      apply (sstep_syscall segs ms model x8 (munmap_eff ms)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model)
               (munmap_model (ms_gpr ms 0) (page_round_up (ms_gpr ms 1)) model) []).
      * exact Hh.
      * exact Hsvc.
      * apply munmap_ok; [exact Hno | exact Hargs].
      * exact Hh'.
      * apply materialize_model_accesses_no_lazy.
        exact (munmap_model_no_lazy _ _ _ Hlazy).
    + intros evs Hss.
      destruct (sstep_munmap_inv ms model x8 evs SError Hh Hlazy Hsvc Hno Hargs Hss)
        as (_ & [(e & _ & Habs) | Habs]); discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_munmap_inv ms model x8 evs (SNext c') Hh Hlazy Hsvc Hno Hargs Hss)
        as (-> & [(e & He & Hc) | Hc]); injection Hc as ->.
      * eapply exec_conseq; [exact (IHfail e He Hbm Hh Hlazy Hfd) |].
        intros tr o (Heq & Hx). split; [| exact Hx].
        cbn [app]. exact Heq.
      * eapply exec_conseq;
          [exact (IH Hbm Hh' (munmap_model_no_lazy _ _ _ Hlazy) Hfd') |].
        intros tr o (Heq & Hx). split; [| exact Hx].
        cbn [app]. rewrite Heq, munmap_model_fs. reflexivity.
  - (* [comment removed for export] *)
    intros ms ms' model bufs code Hsvc Hstep Hte IH Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hbm Hh Hlazy Hfd) |]. intros tr o H. cbn [app]. exact H.
  - (* [comment removed for export] *)
    intros ms model x8 rest bufs code Hsvc Hno Hg Hr Hok Hnb Hcont IH Hbr Hbm Hh Hlazy Hfd.
    apply exec_step; [exact Hh | | |].
    + eexists; eexists.
      apply (sstep_syscall segs ms model x8
               (with_copyins [(ms_gpr ms 1, length rest)]
                  (mkEffect (len_word (firstn (length rest) rest)) [] [])) model model
               (map (WriteEv (Z_to_bv 64 1)) (firstn (length rest) rest))).
      * exact Hh.
      * exact Hsvc.
      * apply write1_ok_n; try assumption. apply Nat.le_refl.
      * exact Hh.
      * apply materialize_model_accesses_no_lazy. exact Hlazy.
    + intros evs Hss.
      destruct (sstep_write_inv segs ms model x8 rest evs SError
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbr Hnb Hss) as (n & _ & _ & _ & Habs).
      discriminate Habs.
    + intros evs c' Hss.
      destruct (sstep_write_inv segs ms model x8 rest evs (SNext c')
                  Hh Hlazy Hfd Hsvc Hno Hg Hr Hok Hbr Hnb Hss) as (n & Hn1 & Hn2 & -> & Hc').
      injection Hc' as ->.
      eapply exec_conseq;
        [exact (IH n Hn1 Hn2 (buf_modeled_skipn n rest Hbr) Hbm Hh Hlazy Hfd) |].
      intros tr o (Heq & Hx). split; [| exact Hx].
      rewrite Heq. rewrite <- (firstn_skipn n rest) at 3.
      rewrite map_app, <- !app_assoc. reflexivity.
  - (* [comment removed for export] *)
    intros ms model bufs code Hte IH Hbr Hbm Hh Hlazy Hfd.
    eapply exec_conseq; [exact (IH Hbm Hh Hlazy Hfd) |].
    intros tr o (Heq & Hx). split; [| exact Hx]. cbn [map app]. exact Heq.
  - (* [comment removed for export] *)
    intros ms model rest bufs code Hnb Hp IH Hbr Hbm Hh Hlazy Hfd.
    exact (IH Hbr Hbm Hh Hlazy Hfd).
  - (* [comment removed for export] *)
    intros ms ms' model rest bufs code Hsvc Hstep Ht IH Hbr Hbm Hh Hlazy Hfd.
    apply (exec_step_only segs _ _ [] (mkCfg ms' model)).
    + apply (sstep_instr segs ms model ms' model); [exact Hh | exact Hsvc |].
      rewrite (mi_account_step_no_lazy segs ms model Hlazy), Hstep. reflexivity.
    + intros evs st Hss. exact (sstep_instr_inv segs ms model ms' evs st Hlazy Hsvc Hstep Hss).
    + eapply exec_conseq; [exact (IH Hbr Hbm Hh Hlazy Hfd) |]. intros tr o H. cbn [app]. exact H.
Qed.

Lemma twm_exec : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  OmniRun.exec segs (mkCfg ms model) (twm_post bufs code (m_fs model)).
Proof. intros ms model bufs code Hte. exact (proj1 twm_exec_mut ms model bufs code Hte). Qed.

Lemma twm_star_admits : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  exists c, star segs (mkCfg ms model) (wevents bufs ++ [ExitEv code (Fs.fs_observe (m_fs model))]) c.
Proof.
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd.
  destruct (exec_realizes _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd))
    as (tr & [c' | c'] & Hm & Heq & Hx); [| destruct Hx].
  subst tr. destruct (mexec_halt_star _ _ _ _ Hm c' eq_refl) as (Hstar & _).
  exists c'. exact Hstar.
Qed.

Lemma twm_star_only : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  forall tr c, star segs (mkCfg ms model) tr c ->
    is_prefix tr (wevents bufs ++ [ExitEv code (Fs.fs_observe (m_fs model))]).
Proof.
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd tr c Hstar.
  destruct (exec_realizes _ _ _
              (exec_star _ _ _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd) Hstar))
    as (tr' & o & _ & Heq & _).
  rewrite <- Heq. apply is_prefix_app.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sstep_mmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  sstep segs (mkCfg ms model) evs st ->
  evs = [] /\
  ((exists e, In e mmap_errnos /\
      st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model)) \/
   (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true /\
      st = SNext (mkCfg (advance_past_svc (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model)))).
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hdecl Hss.
  inversion Hss; subst; try congruence.
  - (* [comment removed for export] *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0) |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (a & Hg & -> & ->)].
    + left. exists e.
      match goal with
      | Hmat : materialize_model_accesses model _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat;
        inversion Hmat; subst
      end.
      split; [assumption |].
      rewrite apply_effect_no_write. reflexivity.
    + match goal with
      | Hmat : materialize_model_accesses (mmap_model a _ model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      right. exists a. auto.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat ];
      discriminate
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite Hh in H6; discriminate
      | rewrite mmap_model_halted, Hh in H6; discriminate ]
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(e & _ & _ & Hm) | (a & _ & _ & Hm)]; subst model';
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6; discriminate
      | assert (Hhn : m_halted
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model) = None)
          by (rewrite mmap_model_halted; exact Hh);
        rewrite (m_killed_of_m_halted_none _ Hhn) in H6; discriminate ]
    end.
  - (* [comment removed for export] *)
    exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (mmap_no_unmodeled segs ms x8 model Hno Hargs Hdecl H3)
    end.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma sstep_cfg_mmap_inv_grant : forall ms model x8 evs st a0,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  grant_ok (ms_gpr ms 0) model a0 (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs st ->
  evs = [] /\
  exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true /\
      st = SNext (mkCfg (advance_past_svc (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model)).
Proof.
  intros ms model x8 evs st a0 Hh Hlazy Hsvc Hno Hargs Hdecl Ha0 Hss.
  inversion Hss; subst; try congruence.
  - (* [comment removed for export] *)
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hn : ~ spurious_refusal_cfg _ _ _ _ |- _ =>
      assert (Hx : x = x8) by congruence; subst x; rename Hn into Hns;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (Hevs & Hcase);
      subst evs0
    end.
    split; [reflexivity|].
    destruct Hcase as [(e & HIn & -> & ->) | (a & Hg & -> & ->)].
    + exfalso. exact (Hns (mmap_errno_spurious segs ms model x8 a0 e Hno Hargs Hdecl Ha0 HIn)).
    + match goal with
      | Hmat : materialize_model_accesses (mmap_model a _ model) _ = Some _ |- _ =>
        rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat;
        inversion Hmat; subst
      end.
      exists a. auto.
  - exfalso.
    match goal with
    | H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      Hmat : materialize_model_accesses ?model' _ = None |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3)
        as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite (materialize_model_accesses_no_lazy _ _ Hlazy) in Hmat
      | rewrite (materialize_model_accesses_no_lazy _ _
          (eq_trans (mmap_model_lazy _ _ _) Hlazy)) in Hmat ];
      discriminate
    end.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_halted ?model' = Some ?code |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(? & ? & ? & Hm) | (? & ? & ? & Hm)]; subst model';
      [ rewrite Hh in H6; discriminate
      | rewrite mmap_model_halted, Hh in H6; discriminate ]
    end.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model (Ok ?eff ?model' ?evs0),
      H6 : m_killed ?model' = Some ?sig |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      destruct (mmap_ok_inv segs ms x8 model eff model' evs0 Hno Hargs H3) as (_ & Hcase);
      destruct Hcase as [(e & _ & _ & Hm) | (a & _ & _ & Hm)]; subst model';
      [ rewrite (m_killed_of_m_halted_none _ Hh) in H6; discriminate
      | assert (Hhn : m_halted
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model) = None)
          by (rewrite mmap_model_halted; exact Hh);
        rewrite (m_killed_of_m_halted_none _ Hhn) in H6; discriminate ]
    end.
  - exfalso.
    match goal with
    | H2 : ms_svc_pending ms = Some ?x,
      H3 : syscall_spec (sys_input segs ms ?x) model Unmodeled |- _ =>
      assert (Hx : x = x8) by congruence; subst x;
      exact (mmap_no_unmodeled segs ms x8 model Hno Hargs Hdecl H3)
    end.
Qed.

Lemma sstep_cfg_mmap_inv : forall ms model x8 evs st,
  m_halted model = None ->
  m_vm_lazy model = [] ->
  ms_svc_pending ms = Some x8 ->
  bv_unsigned x8 = 222%Z ->
  mmap_args_ok ms ->
  place_declined_b (m_kernel model) (m_vmmaps model) (ms_gpr ms 0)
    (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = false ->
  (LinuxProcessSemantics.LinuxProcessSem.Sys.Mm.Mmap.task_unmapped_base
     + page_round_up_Z (bv_unsigned (ms_gpr ms 1)) <= mmap_top (m_vmmaps model))%Z ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms model) evs st ->
  evs = [] /\
  ((exists e, In e (mmap_errnos_when (mmap_refusable ms model)) /\
      st = SNext (mkCfg (advance_past_svc (set_gpr0 ms (errno_ret e))) model)) \/
   (exists a, grant_ok (ms_gpr ms 0) model a (page_round_up_Z (bv_unsigned (ms_gpr ms 1))) = true /\
      st = SNext (mkCfg (advance_past_svc (apply_effect ms (mkEffect a [] [(a, page_round_up (ms_gpr ms 1))])))
                        (mmap_model a (page_round_up (ms_gpr ms 1)) model)))).
Proof.
  intros ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hdecl Htub Hss.
  destruct (mmap_refusable ms model) eqn:R.
  - exact (sstep_mmap_inv ms model x8 evs st Hh Hlazy Hsvc Hno Hargs Hdecl (sstep_cfg_sub segs alloc_forced_cfg _ _ _ Hss)).
  - destruct (mmap_grant_exists ms model Hargs R Htub) as (a0 & Ha0).
    destruct (sstep_cfg_mmap_inv_grant ms model x8 evs st a0 Hh Hlazy Hsvc Hno Hargs Hdecl Ha0 Hss) as [-> H].
    split; [reflexivity | right; exact H].
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)


(* [comment removed for export] *)
Lemma twm_exec_not_errors : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  ~ OmniRun.exec segs (mkCfg ms model) OmniRun.errors.
Proof.
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd Hex.
  destruct (exec_realizes _ _ _ Hex) as (tr & o & Hm & Herr).
  destruct (exec_sound _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd) _ _ Hm)
    as (_ & Hx).
  exact (exits_with_never_errors _ _ _ Hx Herr).
Qed.

Lemma twm_exec_code_unique : forall ms model bufs code,
  twm ms model bufs code ->
  bufs_modeled bufs ->
  m_halted model = None -> m_vm_lazy model = [] -> fd1chan model ->
  forall code', OmniRun.exec segs (mkCfg ms model) (exits_with code') -> code' = code.
Proof.
  intros ms model bufs code Hte Hbm Hh Hlazy Hfd code' Hex.
  destruct (exec_realizes _ _ _ (twm_exec ms model bufs code Hte Hbm Hh Hlazy Hfd))
    as (tr & [c' | c'] & Hm & _ & Hx); [| destruct Hx].
  pose proof (exec_sound _ _ _ Hex _ _ Hm) as Hx'.
  cbn [exits_with] in Hx, Hx'. destruct Hx as (Hx & _). destruct Hx' as (Hx' & _).
  rewrite Hx in Hx'. injection Hx' as ->. reflexivity.
Qed.

End WithSegs.
End WithFP1.
