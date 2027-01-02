(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase17 — HWALK case 17, gzerror(file, &errnum), on gzio_fuzzer's PATCHED ASan harness

    [HarnessDefsP.case_stmtA] at 17.  The model's operation is pure ([ret (file, false)]).  The machine makes errnum's
    4 bytes at [f + 64], in the harness's fake frame, addressable (their shadow byte, [shad f + 8], := 4), calls
    gzerror(file, f + 64), poisons them again (:= -8) and jumps to the join (GzAH/HarnessWalkS' [c17_pre] /
    [c17_post]).
    - The two shadow stores ([sh_store17]): the byte is the fake frame's shadow, which was no client memory at the
      entry (hworldA's last conjunct), so [law_A_keep] at the entry's state keeps env and the frame since the entry;
      it is client memory now (the frame is on the runtime's frames), so [ZA_kit.ART_of_munch] keeps ART.
    - The call by [gzerror_stmtA] at E = f + 64 ([hw_pre17]: its premises after the first store): errnum is a part
      of the pushed frame ([cl_push_laws]' client law), addressable after the store, in a frame of the runtime.
    - The world at the join ([hw_after17]): the call's frame at the driver's client by [law_fdropA] (errnum was no
      client memory at the entry), the harness's cells by the call's frame laws and the stores' single byte,
      errnum's cell from gzerror's post.
    - Section hypotheses: [law_A_keep], [law_fdropA], the stream relations' keep laws, and
      gzerror's A contract and entry. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface I_lift D_defs D_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA GzKeepA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessWalkS HarnessKitA
  HarnessCaseP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessCase17 () := KReplay.lz_vm "##[RI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!tv/!sf24prod01!t-<3nat!se>!sE$2!sEA1!tK=list02I!tkA0C56Stdlib6ZArith6BinInt1Z3add!wH>Z!th>!tI%1!t%<2lt!t$@!vP35Logic2or!t}>2le!x[G1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cells!stc6ImageA5asegs!uR<6shiftr!t;_4GzAH<HarnessWalkS6hw_sh4!s{lDefsP<cl_push_laws!x483and!|_/!xO/eq!s@4!yk30C!{u<fst!uC_1A8RT_iface7fs_size!t:=snd!tw,5Lists7ListDef6Forall00!t[_2Gz5GzRel5fp_of!uNj8SEGTOP_A!~S=subC4!sC&!uN%4List2InC!#7W?;bv_unsigned!t|a6Shadow4shad!|mc5Frame7outside!tfbD_defs7ERRNO_AC!{$78eq_ind_rK!#4o:1K!{`;!#6,<3div!sC=pow!sC<?!#3?$_div_pow2I!xI'9micromega:ZM!s1';!sd%!v8$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKi!}@/!#392uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#@W>!sF$1!t@A=!t@0C!y7<4find!zq<7div_mod!|n83not!{p=mul!#<1<modulo!sF<=mod_pos_bou!tl>!sM$neg!sM25!uV$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!wb<:comparison!#A5=7!sL%eK!~@M3!zhD5Psatz06!sOK2!sOK4!|V>3Pol!#5}-!#DN53!u\N2!sRN1!u6K5!sOK7!#6D?3!sD@2!#6DE8!sJF5!#4cD2!#4cH5!#3#;!#M@&!u&G7!t;I!#6jE3!sIE5!#E@75False!#C%`!#@8'3SHB!umF6!#5$76!#>p$!tWa5D_kitA!#K[&_agree_n!#>V<6of_nat!#B=cCells:!tC%!#GW$!u}4;ZifyClasses7rew_iff!sMB9and_morph!#BC8iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#DJ;2!#NJc;!#NJ%KitA9!#L3%_!#EI83and!#So94True!#>L3!sB/1!zng8!ze%on".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The fake frame [f] (below the stack window's [lo]) and its shadow: [f ≫ 3 + 2147450880] is [shad f], the frame's
    16 shadow bytes lie below [lo], and apart from the frame itself. *)
Lemma f_facts17 : forall f lo, 0 < f -> f + 128 <= lo -> (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  0x7fff7f800000 <= lo -> f + 128 <= 0x800000000000 ->
  f ≫ 3 + 2147450880 = shad f /\ shad (f + 128) = shad f + 16 /\ shad f + 16 <= lo
  /\ (f + 128 <= shad f \/ shad f + 16 <= f).
Proof.
  intros f lo F0 FL F4 LOS F47.
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  split; [exact FS|]. unfold shad, SHB. refine (conj _ (conj _ _)); Z.div_mod_to_equations; lia.
Qed.

Section Case17.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The kit's hypotheses (GzAH/HarnessKitA's section). *)
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** The stores' and the call's laws: [law_A_keep] (the instance's GzAInst/GzEnvA [gA_law_A_keep]), [law_fdropA]
    (GzAInstP/HarnessLawsA [gA_law_fdropA]), and the stream relations' keep laws (the handle across a store). *)
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.
(** gzerror's A contract and its entry on the patched image. *)
Hypothesis GZERROR : gzerror_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis PC_ERROR : pc_of FGzerror = 0x88eb4.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation at_file := (GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation hw_call_pre :=
  (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0).
Local Notation join_after :=
  (join_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     cr_of hpot).
Local Notation hw_ceilK :=
  (hw_ceilA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

(** A store of errnum's shadow byte ([shad f + 8]) by the harness, at a state [Σc] after the entry whose frames are the
    fake frame [f]'s on the entry's: env at the pushed client, the frame at [c] ([law_A_keep] at the entry's state,
    where the byte was no client memory) and ART (the byte is the fake frame's shadow, client memory at [Σc]). *)
Lemma sh_store17 : forall (Σ0 Σc : rts RT) (c : Cl) (s0st s : St) (m00 mc mc' : mem) (O : list (ptr * Z))
    (lo usp sp1 f : Z) (tp : word),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 ->
  envA Σc (cl_push c (f, 1%nat)) s mc O (wz (sp1 - 96)) tp lo -> ART RT Σc mc ->
  rt_frames RT Σc = (f, 1%nat) :: rt_frames RT Σ0 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> f + 128 <= rt_sp0 RT Σ0 - STACK_WIN -> 0 < f ->
  0 <= sp1 - 96 <= usp -> usp < 2 ^ 64 ->
  (forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
     ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] mc mc' -> wmono asegs mc mc' -> mem_inv asegs mc' ->
  stk asegs mc' lo (sp1 - 96) ->
  envA Σc (cl_push c (f, 1%nat)) s mc' O (wz (sp1 - 96)) tp lo /\ frame c s s mc mc' (wz (sp1 - 96)) []
  /\ ART RT Σc mc'.
Proof.
  intros Σ0 Σc c s0st s m00 mc mc' O lo usp sp1 f tp E0 A0 EN ARc FRS SP0 LOW F3 F0 SPU USP NFA MU WM MI ST.
  pose proof PUSH as (P1 & P2 & P3 & P4 & _).
  destruct EN as (ENV & TP & OWN & ICL & IFR & LEN).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (INF : In (f, 1%nat) (rt_frames RT Σc)) by (rewrite FRS; left; reflexivity).
  (* env at c, from the pushed client's *)
  assert (ENc : envA Σc c s mc O (wz (sp1 - 96)) tp lo).
  { refine (conj (P4 c (f, 1%nat) s mc O _ tp lo ENV) (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LEN. exact LEN. }
  (* the store keeps every byte that was client memory at the entry *)
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             outside (fp_of addr O) (bv_unsigned a) -> mc' a = mc a).
  { intros a H0 _ _. apply MU. cbn [outside]. split; [| exact I]. intros Ha.
    rewrite EUS in H0. exact (NFA (bv_unsigned a) ltac:(lia) H0). }
  assert (SPLE : bv_unsigned (wz (sp1 - 96)) <= bv_unsigned (wz usp)) by (rewrite EUS, EUU; lia).
  assert (ST' : stk asegs mc' lo (bv_unsigned (wz (sp1 - 96)))) by (rewrite EUS; exact ST).
  destruct (LAWK Σ0 Σc c s0st m00 [] (wz usp) tp lo s mc mc' O (wz (sp1 - 96)) E0 A0 SPLE ENc ARc KEEP WM MI ST')
    as [ENV1 FR1].
  (* env back at the pushed client: the fake frame lies below lo, apart from the owned blocks (live chunks) *)
  pose proof (af_frames_range RT AF Σc mc f 1%nat ARc INF) as (_ & _ & _ & APF). rewrite fs_size_1 in APF.
  assert (ENV1' : env (cl_push c (f, 1%nat)) s mc' O (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 1%nat) s mc' O (wz (sp1 - 96)) tp lo ENV1); cbn [fst snd]; rewrite ?fs_size_1;
      [lia| | exact (proj2 (af_frames_align RT AF Σc mc f 1%nat ARc INF))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  refine (conj (conj ENV1' (conj TP (conj OWN (conj ICL (conj IFR LEN))))) (conj FR1 _)).
  (* ART: the byte is the fake frame's shadow, client memory at Σc *)
  apply (ART_of_munch RT AF Σc mc mc' [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] lo ARc);
    [rewrite SP0; exact LOW | exact MU | exact WM |].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. unfold aclient. right; right; right; right.
  exists f, 1%nat. split; [exact INF |]. rewrite fs_size_1. lia.
Qed.

(** The handle across such a store: its blocks are live chunks, apart from the fake frame's shadow. *)
Lemma gzf_store17 : forall (Σc : rts RT) (c : Cl) (s : St) (mc mc' : mem) (r : option G) (file f : Z) (sp tp : word)
    (lo : Z),
  envA Σc c s mc (owned r) sp tp lo -> ART RT Σc mc -> In (f, 1%nat) (rt_frames RT Σc) -> api_ok r -> 0 < f ->
  gzf s mc file r -> munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] mc mc' -> wmono asegs mc mc' ->
  gzf s mc' file r.
Proof.
  intros Σc c s mc mc' r file f sp tp lo EN ARc INF API F0 GZF MU WM.
  destruct r as [g|]; [| exact GZF].
  apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s mc mc' file g GZF).
  - exact (proj1 (API g eq_refl)).
  - apply (munch_keeps asegs _ _ mc mc' MU WM).
    pose proof EN as (_ & _ & OWN & _).
    pose proof (af_fshadow_apart RT AF Σc mc f 1%nat ARc INF) as (APS & _). rewrite fs_size_1 in APS.
    assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (FS1 : shad (f + 128) = shad f + 16) by (unfold shad; Z.div_mod_to_equations; lia).
    apply outside_one_of. unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN].
    intros [p n] H. cbn [fst snd] in *. destruct (APS _ _ H); lia.
Qed.

(** gzerror keeps the fake frame's shadow ([cl_push_laws]' frame-shadow law; errnum lies apart from it). *)
Lemma sh4_after17 : forall (c : Cl) (s s' : St) (m1 m' : mem) (sp : word) (f : Z),
  frame (cl_push c (f, 1%nat)) s s' m1 m' sp [(f + 64, f + 64 + 4)] -> 0 < f ->
  (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells asegs m1 (f ≫ 3 + 2147450880) hw_sh4 -> rw_cells asegs m' (f ≫ 3 + 2147450880) hw_sh4.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase17 ()) [] "#$TOp%1p%2p%3p'2p,2Clp,2St!s'$g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15O1!sG%:pB1!t7$;Q1;Q!sL%]S1<p,5framep,7cl_pushf6g003;S1=Q1<g003[S1>f0g004:S1?g004YS1@O1O4O2f5f4f3f2f1g0058S1Ag005XS1BQ1<Q1<O2S1CQ!sq$!st%68S1D!st$6US1EQ!u0%FO2S1GQ1DQ1GQ1EQ!uW%HO2O4g0073S1IQ1CO1S1JO3O7g007SS1Kg007oS1Lf1O2g008MS1Mg008gS1NQ1Df2!sr$2!t3&OO1S1PO!s;+!s%Bg009CS1QQ!s%&2Q!s2,!s%D!wn&R!wE%!s$5S1S!sA;!sK/TO2Q1N!u#J!s%-Q!s%R!sh5O!tmE!s$MS1Uf2O2O2S1Vg009hS1Wg00;6S1Xf6Q1Dg00<CS1Yf3!ub$!v_,Z!wuL!s%-QQ!v|I[!yL$<cS1\O4p,4PUSHg00>8!}T&3ptr!}d&4addrp,3env!|@,6client!|I%livep,9cl_!sD$s!|_,O:g00?SS1]!ss$Q!|&&>O2S1^g00?nS1_g00@HS1`!{M&a!s{/!}P+1f0O2S1bO1!sE,f1O1O3i202fkpB1120i211c!s1$1S1cQ!tE+^Q1_Q1`Q1^O1S1d!t{/Q1bO1Q1AQ1^f0!s?/!t+%O3!t$%!s{'e!s{-!vJ$Q1;!t$$B!vS%!~W$O1S1fQ19!s%$<!vZ%f7!#37+f0O7!{C$Dg00@hS1g!v5%f7O3g00AES1hg00BTS1i!s@,O1O2!~M&C1Q1C!s%$M!sn$!sL%<f0O3Q!ss+9O3S1j!|U&DQ1jQ1h!sQ'!sD$O1O2!sU'!sb$O2O2i222ivpB012!t8$R!x{'!xv$f5O3O3Q1Ng00D]Q1jO2!y1'!wq+;f:O2f9f8f7f6f5f4O7!#7$$!s+5i232lo!vz$3i242tp!s2$4i252s!s2%5i261O!s1$6i271m!s1$7i281s!s1$8!wg1k!wg8!wT3!t}-7f6O2S1l!we1!w{&8!u8%!s>%!u>-12!y-%4!tr%!tm%!th%!tc7m!tc3!th,;!te$a!|i'Q!tW5!s?%!tY9i291X!t4$9!vL':2m'!s2$:!vH';2s!s8%;!tj7n!vO59!y%%!~E+f5!t^+5!~Z2!#;}$f5O2!ti+5!ti'<1n!t3$<i2=1a!s1$=!vN-!tV2o!tV,<Q1>!tY'!t>74!#<E&>f3f2O4S1pO!tm$f3g00EmS1qQ1hf2O1Q1EQ!#>l$rO2!th$!tL+i2>1!#3=$>i2?1f!s1$?!t\'s!t\'!wu9!tL%!tm$!we&!{V-f!#=>$FJS1tQ1^Q1p!#3^/:O1!|Q$Q1Lf4O2!}z$]Q1Nf5g00FaS1uQ18f3O2S1vO2Q1KQ1vQ1qQ1Df5Q1hf4O1O2S1wQ!uJ$2O2!se%g00GKS1xf5O1Q!s`/xQ1wO1!sQ%g00HUS1yf7Q!t5%4!sg%_Q1:f:f5O1f;f5O1O3!}i;!xK'@1x!vJ$@!va%!v\-9!w+-!zB&!s+$!z</1S1z!v},!xU/!y~%g00IcQ1H!wy1!sa'{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23Q1WQ1Xf8Q1DQ1Yf6Q!#<?$[O2Q1\O4f0Q1cQ23!vZ$eQ22!sV&<!sV&:!sV6!sM%]Q1kQ21!sV&@!sV&>!sV6!sM%]Q1mQ20!sV&D!sV&B!sV6!sM%]Q1nQ1~!sV&H!sV&F!sV6!sM%]Q1oQ1}!sV&L!sV&J!sV6!sM%]Q1sQ1|!sV&P!sV&N!sV6!sM%]Q1zQ1{!sV&T!sV&R!sV6zQ1{g00K0S24Q1d!#<C$!}a,UQ1?Q!#Gd$S25!{y0[!{y%dQ!|?&!sY'V!sY,f0O3i2A1lpB012Ag00KN!zv$^Q25Q25O3!sc&!t%7g00KhS26!sF%O2O3!#@>8f[!sE%1S27fI!s4'6!t$+Q27O3Q24!#IG$LBS28fVg00L_!#C1&3O1O1!v:$O2!u;$_!s+$Df0!vJ&DQ28fW!}r$!s8$O3i2B1z!uL$BQ26!sU%Q28fV!sK-2Q1YfV!s~$S29g00M<!s5$Q1Ig00MeS2:O1Q1`Q2:O1g00NQS2;Q1<!s3%oS2<!s3'OMS2=g00P1S2>!s;'P\S2?g00Q;S2@Q2@g00Q[S!w+$R;S2B!uf%RfS2C!tn$LO2S2Dg00SIS2EQ!s<&Z!#K{%T0S2FO7g00TPQ!t3&Q2AO2S2Gg00U2S2Hf0f2Q26g00UdS2Ig00VDS2JO2S2KQ1_Q!s9%df0f2O2Q2JO3dg00WP!tM%f1O3S2LO4S2Mi2C4__ffpB212Ci2D8__varmap!s8$Di2E5__wit!s5$E!#6w$!t{$f0i2F7__arith!sD$FO3O6!wz+Q29!w{&xfVO!tA$NeQ2Ng00WoS2OQ1DfWQ1PO2S2P!ws$g00XPS2Q!si'rQ1LO3S2RO1S2S!x{,X!s\&T!#D1$XiS2UQ1rQ28Q2T!#7~%g00YFS2V!s8,!#7;&g00YfS2W!s@'Q1K!uI$rO2S2X!#8\$Q1LQ2VQ1DfY!t:&Y!sG&!}m$KQ2Z!s|&!sz+ZMS2[Q!sN&!sz$r!xX&\!sz$!s7$!sz%Z!sz&]!sz&^O2Q1NQ2^!sW$!sz-[4S2_Q!sN&Q2R!uy&28Q1Df[!sl&`!t@&L!uW-[ZS2aQ!sA'!s_,!tM$\!s_&b!sD&b!s_'!v_$!s<&!sT+]!sT$!s;,Of^!s^&!wX&f_!x[$!wH&f_!v7&Q2V!s2+!t/,W!s:&Q!w01f!tx%S2c!v}&c!v}0Q2[!sH&Q!vl1fa!s^&d!va&d!va0Q2_!sH&!v[/fb!vP3Q2a!s;'!vJ-f!tS%fc!v>-!s:&!sG&d!s3'f5!}D%\@g00\f!yf'!u^$eS2eO1S2f!ug+f0!u\$f0!sK&S2gf=Q2eO1!sI,8!sI%8!sn'1<!s%4AQ2:g00]Gg00^3S2h!#3n$^\S2!#Km$?!s%4@O1O1S2jO1S2kO1S2lO1S2mO1S2nO2Q!si'_ES2o!s1&n!s-%`O!#7D$2S2pQ!t-%2lO2S2qO3!s^%!s<'jO2S2rQ!tR,@!s]%sO3S2tO3O3g00`mS2u!s^01@O2S2vQ2s!sG$aYS2w!up%AQ2:Q!sT22mO2S2x!s:'q!sC1kO2S2y!s:'o!s+$p!t$'bES2z!uK%bnS2{!tK$!y[$|Q2vO3S2}O3!s$%Q2wO2Q1IQ2:!#R+$!#8r,cWS2~!t$$!s+,g00d5S30!y$$O2f6Q!#9=%O4f2!s2-1!s[/Q!sV%6O2f4!sJ-3!s2,O4Q!#9x+dSS31!#8f+?Q2@!s%$Ag00e7S32!sB7Q2=!s=9B!tU$DQ2Eg00e[S33!v,$QQ1!#GN$3!tK$FO7!shA34g00f>S35!#:l&rO2S36!sc&O7g00feS37Q2@O1Q!u79Q!uN<gGS38!uNU36g00gkS39Q2D!tY'6S3:Q!tW'!seA!v&+!#@$&O2S3;Q39g00hRS3!#bx%i5S3=!t>%!sZ-!|;%3>O3Q34O3!tM'8Q!u{C!x/[!tJ'5O2S3?!w}I?Q35Q!wm-Q!whXQ!vpL<!s+$;!y;'PO2S3@O3Q39!sB'!vg23O2S3AO3Q3?!vb7!t<GA!sr'2!w[+B!tA0!s+%>Q!s=$!th&EQ16O1S3CO2S3D!tI-!s$%Q2GQ2M!#Aj$!#A^$!#AU$i2G4__x1pB012Gi2H4__x2!s4$Hi2I4__x3!s4$Ii2J4__x4!s4$Ji2K4__x5!s4$Ki2L4__x6!s4$LQ1!#8I4!#8t&5!#8t$5!#9d'Rg00iXS3E!#:P$S3F!#=;%5!#=;'f4O2S3Gf7!#=-,!sw+6!sw%6!sw'!sf'Q1Df7!#>H%DQ3Gf8!sd/!sH'4!t_%DQ1D!#W|$Q3C!sN,!s+812G!s+$H!s+$I!s+$J!s+$K!s+$Lf0f3f:fhf4g00j5f;f2f9f1f@O:!#EK$i2M2H0!s2$Mi2N2H5!s2$Ni2O2r!s>%Oi2P2q!s2%Pi2Q2H8!s2$Qi2R2H7!s2$Ri2S2H6!s2$S!sh'T2H4!s2$Ti2U1r!s1$Ui2V1q!s1$Vi2W2H3!s2$Wi2X2H2!s2$Xi2Y2H1!s2$Y!th'Z1H!s1$Z!vN'xQ2PO1!vM$xfWO1!vK&S3HeQ3HQ2OfX!#?z%!#BH&Y!#BH/Y!xd+V!s2+!#BH-!#Ea%!#BH1!#F7$S3I!#BH$3I!s`&!#BH+!sH%!#BH2[!s^&J!#BH$3J!#BH3!sH%!#BH/\!s9%!#BH0\!sN3Vf!#F`$f]!#BH-!#Ft%!sG%^!s3,fQ2g!{q-!#>\1x!#>43y!#@/+z!s+$!#>0$EQ1RO1O2Q2rO3S3KQ!#>5&!#>3%!s~2!#?H'!#?=&3K!sv'|Q2s!#>pC!#>&/2O2S3L!#>E+!#>#$f3!sE&3O2S3M!#>6-!#8{{RO2S3N!#8{HN!#8{~!#8{5A!#8e6BO3Q3N!#<>Lg00k>S3O!vFU!#95+@O3S3PQ!#TY+TO2!vQH!sU&UO2!w9$A!vY6!tgW!tY$!tm&B!t3'[!#3B$Q!x:I!sc%QQ3DO3!tj2!#;$@!#:x$!#:p$!#:h$Q!#:542!#9<$2!#9<2f2!#9|+3O2f4!#9;-V!#qE&Df3!#9`&f4!uO$S3RO!#q?&3RQ3CO2f3!#4'+!#9I@f0f2f3faf1f8f^O!#80$F!#7<$!#7w$!#7r$!#7l$!#7f$!#7`-!#7[&!tk$2TQ1xfX!#rZ$!#rw$!s5$!tb%XO!~8$SeQ3S!#]~$Q1xfYO1!s0$WQ1Xf\f0Q1\O!#>6$Bg00kb!sC$DQ1YfY!#aM+S3T!s[,]!s[0fU!s|&f2O6!s}'!t7+\O4g00l>!s^%!s>$Z!s>$f0Q19!wj'xf[O1!#i;%0O2S3U!#8]%U!uJ&[O1g00mTS3Vg00n4Q1\!#G$&WO2O2f8!#a-,b!#bR+\!#bR+O2faf`f_f^f]Q1AQ!$'V,!#W,%FO2S3X!xD$XQ1HO2S3YO4Q1JO3S3Z!sr,f1f[f6g00oES3[!u:,\!u:+!tg$\O2S3]!u=$\!u=&\O1Q3V!#Ri52n!#}i/3^O1S3_O2S3`O2S3aO2S3bQ1]Q!sw6!$#>+!$#V&!sj%cO2S3dO2S3eO2S3fg00olS3gQ3]Q3a!s+$eg010US3hQ3]O1S3ig0113S3j!v6'KQ1<f0!xW$@!s4%!}`$hQ1K!#}\$O1i2[1y!sH$[!sN%S3kQ3\Q3\!#d/%!v#%lQ3`Q3dg011XS3m!}]-!s%+D!t;0!s19D!sS&!t%$g012>!s7%g012aQ1D!td&4O!#Fe$7!s+$<S3n!vL+!s,%!#er%!s3$O2S3oQ3_Q3cg013EQ1>!td,3V!wx$!t\9>!uY'Vf0O1!tB&@Q3^Q3c!sA'cO2O<S3pOBO<O6f0O4Q3f!t'$!#=,$!#=%'!#<\$1O2!#<UB!#<>B35!#6?+!#:{H!#<s%!#6t'!#6n$!#fV%KQ2LO4!#6z:Q!y=&!#\5%N!#fO$2!#5U-f0f^f\O!#Ec$Fi2\3Hx!#F|$\g013j!|P%f\!y@$!{E'q!}K&h!#[p,3qO2S3r!#E3&2!{w1xQ3r!#uq$!#5C&!#h/$!}U']!}U+2O2S3sO2S3t!sc$sQ1xQ1Df]!{8%!#7q$!#l1$4!zX'!}s&C!#C}$1]Q!sb'!sZ$!sV'3[Q3bQ3fQ!|u/!}g4!yX,3cO1S3uO2S3vO2Q3iQ!}2=!|e+!|Z&vQ!|U_!{x4!{i&uQ!zi/S3w!zl'!zo5!#Dr%Lf1!#[c+!#DQv3A!z\$B!z\&S3x!sVBB!{i$<!sb'CQ!}>&S3y!#C1+!#A+,!tb9!t5R!#TF-7!#@@H!vv'!{e$0!~Y$1Kf1Q1Df0!#3?$!#~O'f1!#@U,Df!#N\%2!|w1!#?N$f0!#~h$f^O1f1O!#Ov$!#?H$!|4$2bO1f4O6Q3qg014DO6O3g015[Q2Q!|<&3X!}B/3Y!t9$1g0166Q!y$0<!#K`<rQ2v!#L/<yQ2t!#KfE!#K\+3M!#bb8!z#p;!z#0!xmN;Q!yq:!tk:!#H6\;!#GxN;!#Gx6!tk,8!vXm!|{11F!#Iu$z!vn[z!so'HO2!|e/6!#J'_f2!|r02!|r-!#Ib&1Q1P!#IE$!#Is'3C!$<Y$!}A'!sa%!#D\${!sP%Kf3Q1DQ3{!u#%2O2Q!#^2&!#J+B!}_&Q1vf^f1f5O5!}f/g016RO4Q1yQ3Z!}J$eO?i2]2Hx!uX$]!#7w$g016n!u]+!#GW%!#r6+!#GJ$!sQ%f]f\O3eO7i2^2S!#[J$^Q3Tf2O6i2_3SHR!s:$_i2`3FS!#[|$`i2a2F!#\v$ai2b3IN!to%bi2c3_H!#a`$ci2d2P8!s2$d!#Bg$n210100001012!s/$0!#9z$Zi2e3_H!#Jb$e!sS'01!sS;f3_H!#c2$f!sSEg3_H!ue%g!tU+!sS<h3_H!#dP$h!sSEi3_H!s3%i!sSEj2P!tT%j!u%Ek2_!zr%k!sR?212Z!sL$^i2l2F!v\%li2m2F!sp%mi2n3FRM!s3$n!s+$?!s+$!wh%:i2o2m!ud%o!s+$;!s+$!wz%1o").
Qed.

(** The call's premises after the first store (errnum's shadow := 4) at [m1]: env, ART and [call_ok] there, the
    handle, errnum a part of the pushed frame with its old 4 bytes a [C4] cell, addressable, in the fake frame. *)
Lemma hw_pre17 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m1 : mem),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  rw_cells asegs m1 (f ≫ 3 + 2147450880) hw_sh4 ->
  envA Σ (cl_push c (f, 1%nat)) s m1 (owned r) (wz (sp1 - 96)) tp lo /\ ART RT Σ m1
  /\ call_ok RT Σ m1 (wz (sp1 - 96)) lo /\ at_file r file s m1 (wz file)
  /\ client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) (f + 64) 4 /\ (exists v, rw_cells asegs m1 (f + 64) [C4 v])
  /\ acc asegs m1 (f + 64) 4 /\ rng_class RT Σ (f + 64) 4.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest m1 HI HW MU WM MI1 SH4.
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest FGzerror HI HW)
    as (EN & GZF & _ & API & _ & _ & AR & COK & _).
  destruct HW as (E0 & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _
                    & _ & NFA & _).
  destruct HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (je & HE) & _).
  pose proof PUSH as (_ & _ & _ & _ & _ & _ & P7 & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts17 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (STK1 : stk asegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m m1 lo (sp1 - 96) STK MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) (fun x Hx => NFA x (or_intror Hx)) MU WM MI1 STK1) as (EN1 & _ & AR1).
  pose proof (gzf_store17 Σ (cl_push c (f, 1%nat)) s m m1 r file f _ tp lo EN AR INF API F1 GZF MU WM) as GZF1.
  refine (conj EN1 (conj AR1 (conj _ (conj (conj GZF1 eq_refl) (conj _ (conj _ (conj _ _))))))).
  - destruct COK as (_ & C2). split; [rewrite EUS; exact STK1 | exact C2].
  - apply (L_csub _ s _ f (fs_size 1 - 8)); [exact (P7 c f 1%nat s (wz (sp1 - 96))) | lia | lia | rewrite fs_size_1; lia].
  - (* errnum's old bytes, a C4 cell *)
    assert (HE1 : rw_cells asegs m1 (f + 64) [CB 4 je]).
    { apply (rw_cells_agree_nw asegs m m1 (f + 64) _ HE). intros x Hx. cbn in Hx. apply MU. cbn [outside].
      split; [lia | exact I]. }
    pose proof HE1 as [[(LJ & _) _] _].
    destruct (Zh_kit.le4_of_bytes je LJ) as (z & _ & EZ). exists (wz z).
    apply (Zh_kit.rw_cells_recast m1 (f + 64) [CB 4 je] [C4 (wz z)] HE1); [split; exact I |].
    cbn [cells_bytes cbytes]. rewrite EZ. reflexivity.
  - (* addressable: its shadow byte is 4 *)
    pose proof (Zh_kit.rw_cells_bytes m1 _ _ SH4) as SB.
    pose proof (bytes_at_nth1 asegs m1 _ (cells_bytes hw_sh4) 8 (Z_to_bv 8 4) SB eq_refl) as B8.
    intros j Hj. exists (Z_to_bv 8 4). split.
    + replace (shad (f + 64 + j)) with (f ≫ 3 + 2147450880 + Z.of_nat 8)
        by (rewrite FS; unfold shad; Z.div_mod_to_equations; lia).
      exact B8.
    + unfold sh_ok. right. assert (U4 : bv_unsigned (Z_to_bv 8 4) = 4) by reflexivity. rewrite U4.
      split; [lia | Z.div_mod_to_equations; lia].
  - right; left. exists f, 1%nat. split; [exact INF | rewrite fs_size_1; lia].
Qed.

(** The world at one more operation done, after the first store, gzerror's call and the second store: the call's
    frame at [c] by [law_fdropA] (errnum, its footprint, was no client memory at the entry), the stores' frames by
    [sh_store17], the harness's cells above sp and in the fake frame kept, errnum a [CB 4] cell again, the shadow
    [hw_sh] again (the second store), the input kept (a client chunk, apart from the fake frame and its shadow). *)
Lemma hw_after17 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (m1 : mem) (s' : St) (m' : mem) (Σ' : rts RT) (m2 : mem),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 ->
  envA Σ' (cl_push c (f, 1%nat)) s' m' (owned r) (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 1%nat)) s s' m1 m' (wz (sp1 - 96)) [(f + 64, f + 64 + 4)] ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m1 m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - cr_of FGzerror <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzerror)%nat ->
  gzf s' m' file r -> (exists v, rw_cells asegs m' (f + 64) [C4 v]) ->
  munch [(f ≫ 3 + 2147450888, f ≫ 3 + 2147450889)] m' m2 -> wmono asegs m' m2 -> mem_inv asegs m2 ->
  rw_cells asegs m2 (f ≫ 3 + 2147450880) hw_sh ->
  hworldA (S i) (fs ++ [FGzerror]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m2 Σ' r file (dp + zlen pre) rest.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest m1 s' m' Σ' m2
    HI HW MU1 WM1 MI1 EN' FRM' RAF FRS' CR' SP0' VS' LV' GZF' (v & ERR') MU2 WM2 MI2 SH2.
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) FGzerror HI HW)
    as (EN & _ & _ & API & _ & _ & AR & _).
  destruct HW as (E0 & A0 & FR & _ & _ & MOK & _ & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & C0).
  pose proof PUSH as (P1 & P2 & _ & _ & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts17 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INFc : In (f, 1%nat) (cl_frames (cl_push c (f, 1%nat)))) by (rewrite P2; left; reflexivity).
  assert (FRS2 : rt_frames RT Σ' = (f, 1%nat) :: rt_frames RT Σ0) by (rewrite FRS', FRS; reflexivity).
  assert (SP02 : rt_sp0 RT Σ' = rt_sp0 RT Σ0) by (rewrite SP0', SP0; reflexivity).
  assert (INF' : In (f, 1%nat) (rt_frames RT Σ')) by (rewrite FRS2; left; reflexivity).
  assert (NFS : forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
                  ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
    by (intros x Hx; apply NFA; right; exact Hx).
  (* the first store *)
  assert (STK1 : stk asegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m m1 lo (sp1 - 96) STK MU1 WM1). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) NFS MU1 WM1 MI1 STK1) as (_ & FR1 & _).
  (* the second store *)
  assert (STK2 : stk asegs m2 lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m' m2 lo (sp1 - 96) STK' MU2 WM2). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ' c s0st s' m00 m' m2 (owned r) lo usp sp1 f tp E0 A0 EN' AR' FRS2 SP02 LOW F3 F1
              ltac:(lia) ltac:(lia) NFS MU2 WM2 MI2 STK2) as (EN2 & FR3 & AR2).
  pose proof (gzf_store17 Σ' (cl_push c (f, 1%nat)) s' m' m2 r file f _ tp lo EN' AR' INF' API F1 GZF' MU2 WM2) as GZF2.
  (* the call's frame at c: errnum dropped (no client memory at the entry) *)
  assert (FR2 : frame c s s' m1 m' (wz (sp1 - 96)) []).
  { apply (FDROP c s s' m1 m' (wz (sp1 - 96)) [(f + 64, f + 64 + 4)] [] Σ0 s0st m00 [] (wz usp) tp lo
             (P5 c (f, 1%nat) s s' m1 m' (wz (sp1 - 96)) _ FRM') E0).
    intros iv x Hin Hx _. destruct Hin as [<- | []]. cbn [fst snd] in Hx.
    split; [unfold USTACK_TOP; lia | rewrite EUS; apply NFA; left; lia]. }
  (* the frame since the entry *)
  assert (MONO : forall s1 s2 (ma mb : mem), frame c s1 s2 ma mb (wz (sp1 - 96)) [] ->
                   frame c s1 s2 ma mb (wz usp) ERRNO_IV).
  { intros s1 s2 ma mb H. apply (L_mono c s1 s2 ma mb (wz usp) (wz (sp1 - 96)) [] ERRNO_IV H);
      [rewrite EUS, EUU; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s m00 m m1 (wz usp) ERRNO_IV FR (MONO _ _ _ _ FR1)) as FRa.
  pose proof (L_trans c s0st s s' m00 m1 m' (wz usp) ERRNO_IV FRa (MONO _ _ _ _ FR2)) as FRb.
  pose proof (L_trans c s0st s' s' m00 m' m2 (wz usp) ERRNO_IV FRb (MONO _ _ _ _ FR3)) as FR'.
  (* one byte changes at each store; the call keeps the bytes above sp and the fake frame below errnum *)
  assert (AG1 : forall x : word, bv_unsigned x <> f ≫ 3 + 2147450888 -> m1 x = m x).
  { intros x H. apply MU1. cbn [outside]. split; [lia | exact I]. }
  assert (AG2 : forall x : word, bv_unsigned x <> f ≫ 3 + 2147450888 -> m2 x = m' x).
  { intros x H. apply MU2. cbn [outside]. split; [lia | exact I]. }
  assert (KHI : forall x : word, sp1 - 96 <= bv_unsigned x -> m2 x = m x).
  { intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_above _ s s' m1 m' (wz (sp1 - 96)) _ x FRM'); [rewrite EUS; lia | cbn [outside]; split; [lia | exact I]]. }
  assert (KF : forall x : word, f <= bv_unsigned x < f + 64 -> m2 x = m x).
  { intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (P8 _ s s' m1 m' (wz (sp1 - 96)) _ f 1%nat x FRM' INFc ltac:(lia));
      [left; rewrite fs_size_1; lia | cbn [outside]; split; [lia | exact I]]. }
  (* musl's errno: every client's memory (cl_push law 9), in the image's statics below the fake frame and its shadow *)
  assert (KERR : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m2 x = m x).
  { pose proof (af_frames_align RT AF Σ m f 1%nat AR INF) as (_ & FA).
    pose proof errno_below as EB. unfold SEGTOP_A in EB, FA.
    assert (SH0 : SHB <= shad f) by (unfold shad; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
    unfold SHB in SH0.
    intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_ckeep _ s s' m1 m' (wz (sp1 - 96)) _ D_defs.ERRNO_A 4 x FRM' (ERRC _ s _));
      [lia | cbn [outside]; split; [lia | exact I]]. }
  (* the harness's cells *)
  destruct HC as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                  & (ve & H10)).
  assert (HC' : hcellsP m2 usp sp1 f rsav).
  { refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
              (conj H4 (conj _ (conj _ (conj SH2 (conj (ex_intro _ jv _) (conj (ex_intro _ (le4 v) _)
              (ex_intro _ ve _))))))))))).
    - apply (rw_cells_agree_nw asegs m m2 sp1 _ H1). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw asegs m m2 (sp1 + 128) _ HV). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw asegs m m2 (sp1 + 136) _ H2). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw asegs m m2 (usp - 104) _ H3). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw asegs m m2 f _ H5). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m2 (f + 32) _ H6). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m2 (sp1 - 96) _ H8). intros x Hx. apply KHI. lia.
    - apply (Zh_kit.rw_cells_recast m2 (f + 64) [C4 v] [CB 4 (le4 v)]); [| split; [apply length_le4 | exact I] | reflexivity].
      apply (rw_cells_agree_nw asegs m' m2 (f + 64) _ ERR'). intros x Hx. apply AG2. cbn in Hx. lia.
    - apply (rw_cells_agree_nw asegs m m2 D_defs.ERRNO_A _ H10). intros x Hx. apply KERR. cbn in Hx. lia. }
  (* the input left: a client chunk, apart from the fake frame and its shadow *)
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  pose proof (L_cfr _ s s' m1 m' (wz (sp1 - 96)) _ (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre
                                            /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m2 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    pose proof EN as (_ & _ & _ & ICL & _).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    pose proof (af_frames_range RT AF Σ m f 1%nat AR INF) as (_ & _ & _ & APF).
    pose proof (af_fshadow_apart RT AF Σ m f 1%nat AR INF) as (APS & _).
    specialize (APF p n INL). specialize (APS p n INL). rewrite fs_size_1 in APF, APS.
    rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_ckeep _ s s' m1 m' (wz (sp1 - 96)) _ (dp + zlen pre) (zlen rest) x FRM' CLs);
      [lia | cbn [outside]; split; [lia | exact I]]. }
  assert (DA' : bytes_at asegs m2 (dp + zlen pre) (gz_bytes rest)
                /\ (0 < zlen rest -> acc asegs m2 (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN2 as (_ & _ & _ & ICL2 & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL2; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m2 (dp + zlen pre) rest p n DATA KP AR2 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree asegs m m2 (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  refine (conj E0 (conj A0 (conj FR' (conj EN2 (conj GZF2 (conj MOK (conj API (conj HC'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR2 (conj MI2 (conj STK2 (conj FRS2 (conj SP02 (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ C0))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of FGzerror + 0)). lia.
  - pose proof (LV24 FGzerror). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

(** Case 17, gzerror(file, &errnum) (pure in the model). *)
Lemma case17A : case_stmtA 17.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 17)) with (wz 0x86958) in HA.
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzerror
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB).
  pose proof (hw_ceilK (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp _ HW) as CEIL.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j1 & j2 & HF) & _ & _ & _ & _ & _ & _ & HSH & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  cbn [dec_op_body fst snd run_op_p run_op calls_of].
  change (b :: d') with ([b] ++ d') in HW.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  rewrite GRET. eapply implMA_pure_l with (y := gzerror r). rewrite <- (GRET _ (gzerror r)).
  (* the walk to gzerror's entry: errnum's shadow byte := 4 *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. eapply c17_pre with (lo := lo) (hd := wz file); first [eassumption | unfold USTACK_TOP; lia]. }
  intros c1 HA1.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & SH4 & HF1) & HA1'). clear HA1.
  destruct (hw_pre17 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp ([b] ++ d') m1 ltac:(lia) HW
              MU1 WM1 MI1 SH4) as (EN1 & AR1 & COK1 & ATF & CLE & ERR1 & ACC1 & RNG1).
  pose proof (GZERROR r file (f + 64) API) as CON.
  assert (E64 : (f + 64 =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite E64 in CON. cbv iota in CON.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact CON. }
  { exact EN1. }
  { exact (conj ATF (conj eq_refl (fun _ => conj CLE ERR1))). }
  { cbv beta iota. constructor; [intros _; exact (conj ACC1 RNG1) | constructor]. }
  { exact SKB. }
  { exact S16. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact AR1. }
  { exact COK1. }
  { exact CEIL. }
  { exact FKB. }
  { exact CRB. }
  { exact LVB. }
  { rewrite PC_ERROR. exact HA1'. }
  intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK').
  cbv beta.
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA'.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & _ & (GZF' & ERR' & _)).
  cbn [ms_mem] in AFT. cbv beta in EN'.
  assert (ERRv : exists v, rw_cells asegs m' (f + 64) [C4 v]).
  { revert ERR'. destruct (snd x) as [e|]; intros ERR'; [exists (gzw e) |]; apply ERR'; lia. }
  pose proof (sh4_after17 c s s' m1 m' (wz (sp1 - 96)) f FRAME' F1 F4 SH4) as SH4'.
  pose proof AFT as (_ & MI' & _).
  (* the return walk: errnum's shadow byte := -8, then the join *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
    [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
  { intros ms <-. rewrite (ret_pc_even 0x8696c) by lia. eapply c17_post; first [eassumption | lia]. }
  intros c2 Hc2.
  destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & SH2) & Hc3). clear Hc2.
  pose proof (hw_after17 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp [b] d' m1 s' m' Σ' m2
                ltac:(lia) HW MU1 WM1 MI1 EN' FRAME' AFT FRS' CR' SP' VS' LV' GZF' ERRv MU2 WM2 MI2 SH2) as HW2.
  replace (S (1 - k)) with (2 - k)%nat in HW2 by lia.
  change (zlen [b]) with 1 in *.
  eapply join_after; [exact HW2 | eassumption | exact (croom_hroom k r ROOM) |].
  eapply asta_mono; [exact (asta_true RT Σ' _ _ c2 Hc3) |].
  intros ms E. subst ms. unfold case_st. reflexivity.
Qed.

End Case17.
