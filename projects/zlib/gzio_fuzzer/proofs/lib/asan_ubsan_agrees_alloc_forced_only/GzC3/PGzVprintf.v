(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 858a87d5fd1d152f30c3f46ac7dbd591 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import TacG1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVFrame GzVLists PGzPrintf PGzVacate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC2W Require Import C2WErr14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzVprintf () := KReplay.lz_vm "##w+I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG!u<=3mulC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzC3:PGzVprintf1V@swrap32_small_c3!tZ=sub!sC<>pow_pos_nonneg!xZ84True!x[>:pow!sf&K!sf72eq01!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list02I4!sg&9micromega:ZM!s1';!s|%!wS$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB!x[=!sF%!w@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xR8!t|34K!t|L!su77EnvRing5PExpr!{LF3Op2!#5r-!uO8!y5=6option!t7K5!u%E!sIF!vfG5!sJF3!t9E7!#:<=N!ul8!sg26!sIE4!z4<8B!ty&!sH6!~%-CZ!sT$Checker_sou!zi?bool00K!sFA1I!#8F:0!tZA=!tZ0!sR6!}s&4find!#;$<oppC45stdpp9bitvector;definitions8bv_swrap!t1+!sj&:!s,%_dec;Z_lt_le_dec!uF26Specif7sum!v-%!uf:x00I!tV@2bv00!tyA7Z_to_bvC!t173iff!#<R9x01!sY88eq_ind_r!s^83and!s_:7and_!w=@addC9!#@sl3Lib7ZBridge;!u|&_eqm!{zE3!#3VH!u^96!v?%!u]<6modulo!sF<9mod!#Bd$!ys34Zdiv?Z_mod_plus_ful!#DE~f1V>!#DE&mod_c3I!wen2Gz6GzDefs4gzst00C!t'q;GzContracts5gz_okC!u4x6x_have!t'y3g_x!u,|next!t'zg_size!x@~7POS_MAX!u6y5x_pos!u5~6in_in!wD}mod!zPz4g_fd!u-|wa!v3{8g_direc!t,z5g_how!t&y7g_star!u0}eof!x@|past!v5|level!t+y:g_strategy!u5|rese!#7$}kip!t'}eek!#CP<eqb!zk}rr!t&zs_ain!vP}trm!t'zs_nou!y_{s_aout!#J]8no!~:{GZ_READ!t+y4zle!xW{b_data!u-zg_!z_t5GzRel8out_li!#FEz5g_out!#RD+5Lists7ListDef6Forall00C!#Um:3sn!#?Z|path!#81{ag!#3Z{7set_ain!#NSx3gzx!#W?3!#ZG,prod00!tJy5gzbuf!tL>!#a/&!tNz6gzstrm00K!}}zzst01!y+~pos".
Open Scope Z_scope.

(* sb zero, next[size - 1] = 0: the stored byte, a literal, as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 (Z_to_bv 64 0) => constr:(C1 (Z_to_bv 8 0))
  end.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite !Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** The next_in pin for a write handle with its buffers: gz_fields' last conjunct, stated
    on its own. *)
Definition ni_pin {ptr DS IS : Type} (g : gzst ptr DS IS) (inp ni : Z) : Prop :=
  g_mode g = GZ_WRITE -> g_size g <> 0 ->
  match s_src (g_strm g) with
  | SrcIn off => (ni = inp + off /\ 0 <= off <= zlen (b_data (g_in g))) \/ (ni = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
  | SrcUser _ _ => True
  end.

Local Ltac flia ::= flia_g1.
Local Ltac zt_ins Wq A sT k kfail ::= zt_ins_g1 Wq A sT k kfail.
Section V.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (vsn_stk vac_stk : Z).
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis Hzri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
(* zlib 1.4: gz_error(state, Z_OK, NULL) at entry *)
Hypothesis ERR : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.
Hypothesis Hinit : gz_init_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hzero : gz_zero_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hcomp : gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hvsn : vsn_call psegs gops addr env frame vsn_stk.
(* zlib 1.4: gzvprintf's second vacate is a call *)
Hypothesis Hvac : gz_vacate_stmt gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok vac_stk.
Hypothesis Hstk_err : 48 + stack_of FGz_error <= stack_of FGzvprintf.
Hypothesis Hstk_init : 48 + stack_of FGz_init <= stack_of FGzvprintf.
Hypothesis Hstk_zero : 48 + stack_of FGz_zero <= stack_of FGzvprintf.
Hypothesis Hstk_comp : 48 + stack_of FGz_comp <= stack_of FGzvprintf.
Hypothesis Hstk_vsn : 48 + vsn_stk <= stack_of FGzvprintf.
Hypothesis Hstk_vac : 48 + vac_stk <= stack_of FGzvprintf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hvsn_nn : 0 <= vsn_stk.
Hypothesis Hvac_nn : 0 <= vac_stk.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** What gzvprintf does to the entry's handle [gE] so far: the mode and the fd kept, the position used grown by
    at most the text, x.pos not lowered ([GzContracts.gz_step] for 80). *)
Definition vp_rel (gE g : G) : Prop :=
  g_mode g = g_mode gE /\ g_fd g = g_fd gE /\ gz_used g <= gz_used gE + SN_TEXT_MAX /\ x_pos (g_x gE) <= x_pos (g_x g).

(** gzvprintf's post, for the entry's handle, registers and world. *)
Definition vp_Q (gE : G) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) : option G * Z -> St -> machine_state -> Prop :=
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => owned dblocks iblocks (fst r))
    (fun r s' m' a0' => res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX
                          file r s' m' a0').

(** gzvprintf inside its 48-byte frame at [pc] (zlib 1.4): the entry's ra and s0..s4 in the frame, the other
    callee-saved registers as at entry, [Rr] what the code point needs of s0..s4, a0 and a1; the handle [g'] at
    [file], with [wr_c3] and [vp_rel] from the entry's [gE]; the world framed from the entry's, memory at and above
    the entry sp unchanged.  ([Rr] reads s0, s1, s2, s3, s4, a0, a1, a2.) *)
Definition vp_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (gE : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r20 t3 t4 t5 t6 : word) (F' : bvmap 5 word)
         (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  r18 r19 r20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom psegs)
    /\ Rr r8 r9 r18 r19 r20 a0 a1 a2 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ wr_c3 g' /\ vp_rel gE g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

(** The address of a handle's [in] (0 before its allocation). *)
Definition in_addr (g : G) : Z := match b_ptr (g_in g) with Some p => addr p | None => 0 end.

(** A pure callee ([gret] of its result): its contract is a run to its post. *)
Lemma implM_mret_evt_c3 : forall {A} (a : A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM psegs (mret a) s Q ms -> evt psegs (Q a s) ms.
Proof. intros A a s Q ms H. unfold implM, mret in H. exact H. Qed.

(** A one-byte cell as a byte array. *)
Lemma u8arr_of_C1_c3 : forall (m : mem) A b, rw_cells psegs m A [C1 b] -> u8arr psegs m A [b].
Proof.
  intros m A b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma rw_C1_of_u8arr_c3 : forall (m : mem) A b, u8arr psegs m A [b] -> rw_cells psegs m A [C1 b].
Proof.
  intros m A b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma rw_cells_hd_c3 : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c].
Proof.
  intros m A c cs [[W B] R]. cbn [cells_wf cells_bytes cells_size] in W, B, R.
  apply bytes_at_app in B. destruct B as [B _]. destruct W as [W _].
  split; [split|].
  - cbn [cells_wf]. split; [exact W | exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size]. destruct R as (R1 & R2 & R3). split; [lia|]. split; [lia|]. intros i Hi. apply R3. lia.
Qed.

Lemma list_ext_c3 : forall {A} (l l' : list A), length l = length l' ->
  (forall i, (i < length l)%nat -> nth_error l i = nth_error l' i) -> l = l'.
Proof.
  intros A l. induction l as [|a l IH]; intros [|b l'] E H; cbn in E; try discriminate; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). cbn in H. congruence.
  - apply IH; [lia|]. intros i Hi. apply (H (S i)). cbn. lia.
Qed.

(** Two 8-byte cells at one address hold one word. *)
Lemma rw_cells_C8_same_c3 : forall (m : mem) A v w cs, rw_cells psegs m A (C8 v :: cs) -> rw_cells psegs m A [C8 w] ->
  v = w.
Proof.
  intros m A v w cs H1 H2. apply rw_cells_hd_c3 in H1.
  destruct H1 as [[_ B1] _]. destruct H2 as [[_ B2] _]. cbn [cells_bytes cbytes] in B1, B2.
  rewrite app_nil_r in B1, B2. destruct B1 as (_ & _ & B1). destruct B2 as (_ & _ & B2).
  assert (E : le8 v = le8 w).
  { apply list_ext_c3; [rewrite !length_le8; reflexivity|]. intros i Hi.
    rewrite <- B1 by exact Hi. rewrite <- B2 by (rewrite length_le8 in *; exact Hi). reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.

Lemma swrap32_small_c3 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma swrap32_mod_c3 : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  intros a b E. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite (Zplus_mod a), (Zplus_mod b), E. reflexivity.
Qed.

(** [addw]'s result for [avail_in + len] (below [2 * size], so below [2^32]) as a 64-bit word [Y]: [Y] is the
    sum below [2^31], the sum's 32 bits sign-extended above. *)
Lemma swrap_word_c3 : forall X sz, 0 <= X < 2 ^ 32 -> 0 <= sz < 2 ^ 31 -> X < 2 * sz ->
  exists Y, Z_to_bv 64 (bv_swrap 32 X) = Z_to_bv 64 Y /\ 0 <= Y < 2 ^ 64 /\ (X < sz -> Y = X)
            /\ (Y < sz <-> X < sz) /\ (sz <= X -> bv_swrap 32 (Y - sz) = X - sz).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#$8lp%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1!s/%<O1S1=O2S1>O2S1?O2Q11Q14Q15f1Q16Q!sm$g004DS1@Q!s%,!so$!sj%AO1S1BO2S1CO2O2Q15f3g004iS1DQ1:f2O2S1EO2Q12f3f4O2S1Fg005FS1Gg0075S1Hf5!s?%Ig007RS1J!tG$!tg$KQ15Q13Q1:O2S1LQ12!s4$=!t8$!s1$>O2pB1!vf$M!s/'N!sN'!s\$Og008:S1Pg008VS1Q!t,%f1O3pB0000i202HapB0120S1RQ1OQ1P!si'!t-+pB1!sF$SQ!to&!ul$TQ!td,B!td,C!td,U!s/'V!t#'!tO%B!tO,!tI'W!tI1C!tI3X!xm$9:S1Yg009Tg00::!u_'O2Q1LeS1ZO1S1[Q1Uf4Q!s3%\Q1Mp-0Q!z#':[S1]g00;;S1^g00;gS1_g00<SS1`!sI%=<S1a!s1&eS1bQ1bg00>DS1c!xh$2S1dQ!sS$Q!sN$Q1bQ!sA$2S1eg00>c!sc%?L!sC$:O2!sN'cO2S1fO3O3O3g00@5S1gO2g00@aS1hQ1^O1!s?$AAS1i!s5$g00AaS1j!sx%B?S1kQ10!yp%l!v0$B]S1mQ10O1O4S1ng00C;S1o!s8$g00CYS1pg00D=S1q!s;'DhS1rg00EGS1sQ1sg00EgS1tg00FGS1uQ!sQ&Q1rQ!sG$Q!sB%kS1v!tX%GVS1w!uJ$!|j&2S1xg00H9S1yQ!sA&9O2S1zO4g00H`S1{O7g00I@S1|Q1sO1Q1p!t77Q!tN9Q!tI$Q1zg00IbS1}g00JIS1~!t_%JlS20!w6'S21Q1xO3O4Q1{O7Q!t?Ag00KOS22!sB:L3S23!sB7f4O6S24!t~CQ!ty$LWS25Q10Q21g00M:S26Q1<O1S27O3S28!ty&S29!t~-!tb9!t?@g00MX!t6$!t<&Q26Q1AO1O3S2!v9$;Q1yg00N;S2<!tp'xO3S2=!vM+!uG?2=Q1}Q2:!sS&O7O8O8O8g00N^!s],tO2S2>g00O@f0f2Q!}k$P2S2?g00PRS2@!{^$Q2S2AQ!s;$QLf!{>$Q2@O3dg00R8!tl$3f1O3O4S2Bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__p!sB%6!~~+Q12f1f0!#7q$1Q!#7b$1f4Q15f2Q1>!#3o$1Q12g00RWQ1CO1S2CQ1H!#8-%2D!#5]$2DQ!#8b$!#4r'!s+/124!s+$5!s+$6f0!#5K$f<O2f;f<f7f8f:O6i277__arith!uH$7i286__sat3!s6$8i29!s6%1!s6$9i2:!s6%0!s6$:!s<';!s<%2!s6$;!sb%O2!#6}$Q1FQ2A!yO%S4S2EQ27Q1IO2Q1IO3!u%%g00S[f5!uI$g00TBS2FQ15!s8&!u3$Cf5!v;$!s?%6!s?/6!s[%b!w%'1Q2Ag00U<!zX$8!{l&GO1S2HO1S2Ig00U_S2JQ2HQ!t^$f8O2S2KO2S2LQ!s>$f0O2S2MO3!wT$1!v^&!s;$NQ15f0!#=X'Q!t$%OO2S2PO2O2S2Q!sX$5f8f7O2S2R!uv%f1f9!ug'Q11g00VES2S!st$f7O2Q2R!#=`$!t]&T!s]%!tp%Q1Hf1f8!y6%Hf9!sI%U!sv'O2!s$%i2<1Y!z2$<O2f0Q15f7!vt'V^S2V!vB/Q2IQ!u{/9O2S2WO2Q!un'!u?+!t=&X!u?+:!u?-Q!u:'8O2Q2X!u:%8!st%Y!u:59!u:':!sI%Z!u:3!u5%S2[f8g00W8S2\Q10f8!u-1M!wn&9O2!wk2!s|$]!u,$Q!wX%!s]$!u3':!u342X!u,%!t|22ZO2Q!tm5i2=1z!tr$=g00WVS2^!vj/!vH%_Q2_!te2!s>$`!y,$!te&S2a!tP$!y6'9f9O3S2b!#@a%2c!tn'R!y1$S2dQ!y'22UO2S2eQ!xw,S2fO2S2gO2S2hO2Q1Y!th$_O2Q2^Q2aQ2hQ1KQ1NQ1RQ!#BL'!z|%i!#BL+2O!#BL'2P!#BL'2j!s/'k!#BL/2O!#BL32l!#BL/!sk,!#BL%2mQ1TQ1VQ1WQ1XQ1[Q1UQ1\Q2jf7!#B7$2nQ1M!xb$!#@F$Q!#@?%Q!#@/$1O2S2oQ!#?n%!#>$:!#:~UQ!#=|%3O2S2pQ1yQ1z!#<&'qQ29O7S2r!#<0B2q!#=LE!#<1,HO3S2s!#;9,Q2>Q2B!#:$$!#9t$!#9k$!#9c$!{r'!#4:&>!yf%tQ!#K%,!y{%!#8b-f0fBf@O2S2u!#8>&>!#7`$5!s6$>!#7`$!#7|$!#80-!#7~-i2?!sZ%4!s6$?!s`%!yt$cQ2gQ2Rg00X1S2vQ!}<'1>O2S2wQ2b!s9&:!s9$Q2v!|&&:O2S2x!s@&CO2S2y!{z&;f;O3Q!sB%;!#8C%YQ10f=O2i2@2H!v/%@i2A2H!#3A$Af8O5i2B2H!#<l$Bi2C2H!zW%Cf7O5i2D1H!s5$D!u,$dQ2fQ2vQ!}T'!tj%dQ2`Q2wQ!u>/CO2!#5D%!#4k%zQ2zO2Q2]Q2yQ2^Q15f<f;O2S2{Q15f=f<!|K,|Q2|Q2{f!tX%@S2}Q2}O4!u&%!tx%f7O5!tv%!tm%f6O5f3O4!s$%Q2KQ1Gf8!}w1!|T7!#KX+!|J2!|@E!ztG!#By&S2~!#FxA!|,>!#Fq93O6S30!#Ey`Q2;!}n0Q2~!#Dt$!|cA!s+$!#C2'!|f$C!#Bm%4f!#Bw'Q2C!s3%5f2!#Bb8!#B\&6!#<o$?!yg$f?f7f=O!|C%7!|wGO2O6O4i2E2Hl!ti$Ef!ud$2Q1C!#>n$V!ub$[g00XNS31f8Q1HQ2P!|~%32O2S33Q!#:=+!#@i%Q33!#;z2!s9$Q15Q33!#::&34!#::-Q31f9Q!sy%5!#@U+S36!#:B%!sb$f7O2S37!#:L$38!#:L21HQ35f8O2S39O2!#:S-3:O2S3;O2S3<O2g00XkQ2KQ33!{QG!{NC!#L:@ZOS3=!tr$<!u^$=!{N&2:O3S3>Q28O3S3?Q1~!#8j,7!#QI&3@!sG$O3g00[2S3AQ3>!z3+!#7gB!vx'!v7$1!z,&S3B!x-&CQ1D!t9'!s9&DO2Q3B!vU$!#7u$?O1!ygM!t?38!t?&E!#5H$!t+%E!uB%YS3F!sS0!#5T$S3G!tY&H!sV$S3I!u@,1Hg00\5S3J!#:1%S3K!|Q&H!#8A%S3LO!ux%=Q2\!t/$JQ3H!sB&M!sr/!}5'!sX,S3N!s['HQ3N!y2~v!y#-?!xy$Q3AQ!#R+'!y&%O!xWR1HQ3C!v-+!v@'P!x<-@!x<P3Mg00\U!v]%!#8b~!#8b@2:!#AZ03Q!#8bY30Q!#WBbQ!#C7$3?!#VgG3?Q1}Q!#Xh'!#8qT2Q1C!#T{$1f2Q!#fa'!#b>$!|D$!#8p$!xY&R!#6b%R!#C6%!#9,>2Q13f@O2f@f8f>!#9,O3O6!|d$I!t5$g00]8S3S!y=$!#3S+!sK$Gf0O6!s\$D!#7O&KQ1H!#A9%O3S3TeQ3T!}'&1H!#CQ&3U!{<,!~K$2PO2S3V!tE$1f:!#8w%W!#9B$!~N'!z`/2iQ2kQ2lQ!#I~<Q!#Iw;!}wK!#7r$3O!#7b%3@Q2sO3!~&%!#86+!~3$2s!#7n%S3X!#7fT3P!#7Q-!v'%YO2!#7{$!v&%Z!~E-C!~E0!#HCG!s+$!#H9'!tF+UQ!t6%5O3Q!#7V'3L!s<$S3[!wl/Q1Hf;!#87$!to%\Q3V!#725L!sE&]!sc-\f0!x4,Y!s9$]O2!sU$[!sU$Q3SQ3L!ux/!yv$W!yv/!s3$i2F2Ew!s9$FO3Q2^Q34Q3<!y2y!#4+9r!#3hfX!#3hHXQ1}Q!#O>Q!#O+%!#Bv$1f1!yX&^!#3D%^!#O?5Q!#O7&!yh[^Q36Q3;Q2R!wQY!#cg,]Q1^Q1_!#n~&!#o/'eQ!#nW$Q1gO2!w~'O3S3_!#U0+j!sP$!#n'$f!s6+!s+%lf2!sA'O4!s2/O4!#LBe!#mg%@Q1;!#C_$`O!#lIGQ!#;5[!#lFB3`!#i}1!t6,!z1B3A!#<}+!#jZ$!#:sE5!#:y0!#Lo$f!v%$a!#;0%!s3$b!#h~'!#vB$O2S3c!#JC+3!zl$f3!#IQ&!#;&9!#hg2BO2S3dfBfCf:f;f@!#3=%!{6Z!#hG%2^Q38Q3:!s/$7Q2X!tU%!{K$5!#KQ%!s9&37!#41]!#]95n!zQ`!#3=$1x!zA4!{-F!s['S3e!xfI!x]+Q3Zf1!#R7$1f!#3g1!w{%f0!wh%O3!wdg!#3q\!zc,!#3C-!w:D3e!~'~!~'A1x!~';!#XU95O6!}qSi2G4__p!#^C$G!vE1aQ3bQ3cf6!}LG!s+$Gf!y&%1fC!~1%BO2Q!}Y07!xseO4Q2T!#@H%2eQ!#?X'!#V-+Wf9O2S3fO2!#?j+g00]]Q39Q2U!}l|!#E-D2=!#Uj&!#Dp$8Q3@O3!#Du%!#P=+3X!#~g/!}GM!#T[,!#7/$Q1DQ1!#OR$!#V~+g!#H`%hO2!vN$!}y$!#EB&!}l/O2!wu_!t\,2UQ!t;$39!#EJ-2Z!s<%!u-,K!#EJ&f:!#Lo%!#Dq'3S!sV$!u1$3Q3f!#DT'CO3Q2Uf4f0O1O6!sT$D!#d'&O4i2H2Hh!s<$Hf0O1i2I1si2J1ln200112I01021112J!s'$!sy$Ii2K4Hlo!#EJ$Ki2L3HXs!sk$Li2M2H!s2%Mi2N2HX!s2$Ni2O2s!#rA$Oi2P1!s=%Po").
Qed.

Lemma gz_ok_ain_c3 : forall (g : G) a, gz_ok g -> 0 <= a < 2 ^ 32 -> gz_ok (set_ain a g).
Proof. ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#1=7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g00_JS10p,3ptrp,2DSp,2ISO3g0000S11g00`gS12!sH3f1O4g000NS1!sR$iS14g001ES15f1O2g001cS16f1g002?S17g002\S18g003:S19g003_S1:O1O1S1;Q18Q19!s%1!sB$O1S1<!s,%=O1S1>O2S1?O2O2Q!u/5Q13!s%$4Q15g00bHS1@g00ceS1A!u940O4S1BO1S1CO2Q16Q1CQ17Q!tZ$g004DS1DQ!s%,!t\&O1S1EO1O2S1F!tT%!tA0e?S1GQ!s}%HO2!s>$Hg004iS1IQ1;g00f\S1J!t\9KO2S1L!s}0g00RWS1Mg00h9S1NO1g00i\S1O!t4&P!t4&PQ1N!s`&g00k8S1Qg00lZS1R!t;9SO1!t1$Qg00n7S1T!sM7!sJ&!uW&Q1K!vI&KQ!uu48Q1<O1S1Ug00oRS1V!tE9W!t~&W!xa7!s%/DQ1EO1S1X!w?'!s$/S1Y!tM+Qg010oS1Z!u7>Qg012NS1[!u[Eg013jS1\!u59]!uw&]!yB+Q!tp$2S1^!t`05HS1_!t`B6dS1`!sJB8AS1a!sJB9_S1b!sJB;@S1c!utH<^S1d!ut9e!ut&eQ!ud+g00Q2S1fQ11g01>;S1g!sb7g00P2S1h!sM%?XS1i!sm$5O2!yo$8!|p$n010!s#$20000O3!u4+@5S1j!u4HAQS1k!sJ,g01BmS1l!uF9mO3S1n!uK&nQ!#3_&!sw0DJS1o!s_,Q!s[%p!{,&pQ!}g1!s^,EgS1q!s^4r!t;&r!t;&g01GDS1sQ!v`$Q1Sg01G]S1tO3O1!sr$!sj0!u>51O4O3Q1I!zK$J!sE7S1uO2O2pB1000!tx&!t>+KQ15!t9%!x0&I;S1v!s1%JVS1w!sx%g01L3S1x!tM8!uu$IQ!xK$Q1iQ!#3x51O4Q1tO2S1y!xZ'Q1;!x]1Q!tv$3!tv%!yp$1MNS1z!x%7!u5'v!s+$!ts,NlS1{!tsFy!}r'!z34!tT6PHS1|!s]$!z'%6Q15f!vh$6f0!#4u0=!#4Q'2O2i201cpB0120S1}g01PiS1~!tz'0AAS20Q11O1g01QFS21!{G83S22!{p&6!ug&2!uC$>O2!|'%RcS23!|'9O2!s$S!{+/Q1@Q!#<$4g01TAS24!t@44f1O5S25O4S26O1S27!{S%27!#8|45Q1GQ!sL%8!|Y%28!{+<Q!sz%9O2S2:!so2MQ1NO1Q1O!st&;!st&;!#;V+Q1Q!zR6!s{&<!#5z&Q!#;H4!sI$!#;I129!uK&9!uK5UQ!#;<4!t5&=!te&=Q!#:X-Q!#:S4!tB/QQ!#:O4!tb7!#:K4!tD&>!tz&>Q!#:<-Q!#:74!tD2`!sFBa!sFBb!sFBc!uLHd!uL:?!uL&?!uL/!~n%g!sY8!#4I+2?!#9iHQ!#9d4!tq8!#9`,!#7C5!t~&@O3S2A!u'&A!#9\5Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4!#FF%2C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g01U_!#;L$g01W;!u'1O2S2H!sD,[S2I!sG%O1Q!s1-1!s%Hg01Y9Q2HO!s0$[!uF,O!#:=H[:S2!#AA4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2[O!#;=;O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg00X1S2^!zZ-@fGO1!zL%!s2%!#6&%S2_!{'1G!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<%S2b!sT1FO1S2cfF!t[$fF!tV+d!sM,2cfE!sE%E!sE$S2eO2S2f!tx/!t_%gQ16fC!sK&hO2S2i!sK-Uf!#EU$fB!#82%S2j!t40!#HQ$f?!tS+k!sE0=!sE%=!sE+l!tP0;!sE%;!#5K%S2m!sd0:!sE%:!sd+n!sE0!#N?$f!#N>&S2o!sE08!sE%8!sE+p!sE0!#QJ$f!#QI&S2q!sE06!sE%6!sE+r!u005!sE%5!u0+s!sB$fQ11f!#7B+f5!#7ABS2t!tE03!s~%3!tE+u!tE/!#7C/f1O3S2v!sW$Q2v!#7&B!sU%w!x=$Q2wQ!zI'x!sX'!s[+q!s[3y!t2&y!#7'2fF!#7&9f2O3S2z!{`&DO2S2{!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$>O2S34!x},<!x}%<!x}'35!s,%6O2!s$MQ13Q!#4S$!#3~$!#3V$!#35$!~q%!~R%!~9%!}x%!}_%!}F%!},%!|l%!|S%!|:%!{y%!{`%!{,%!zl1fcO2S37Q16fc!yP&S38!sN$!z3$!xt%!wa=!#Q54cQ2ZO5S39O4S3:Q!w8'S3;Q!v1QO2Q!#7]4H!#7],HO1Q2{O!|_1!#7P+!sQ,!s2$!#Hf-!x%'G!x%%G!#6Y$3<O2S3=!um$d!vC0DO2S3>Q16fD!sQ&?!tC0UfC!t9$fC!#H5-!t4'@!t4%@!y7+@!sE0!#[>$f>!sE+A!tJ0!yu,!#4t$3B!sd0!#7E+!sd&CQ!x}>!s|+!#69+!#FI0f5!}v,6!#F2G!tW'4!sx%4!tW&!t</!#5i0!|g$D!sT$Q3D!#5iC!sU$E!v}$Q3E!x_2!sX'2z!sv%2z!#5U3G!#5U:3O3S3F!#5U%EO2S3G!#DC8fD!#5R?C!w>%H!#5R/H!#5R$3I!#5R<!#X/E!#G84I!#G:POKS3J!#6<'!#7F-3I!#6&<!#XKJfEO3S3K!#Cv13KO!#Cv%2lO2!s$QQ2^!z_&eO2S3LQ16fe!xA$S3M!y:1@fI!#Cr,I!#Cr'!sL1G!sL'4!s2&Q3GO!#38:!sQ,!s2$!#386H!{L%H!|}+NQ13Q!#3;$!tD'!yc%OQ2e!t60Uf!{[$4fD!#3'6!#bQ$fA!t#+PQ1!#87&!t#+!#C1+!~j&Q!tL$5!s+$!~W:!sc+!#B'+!~Q26!zu,7!~QP!#B?+!w@/3LQ3MO!~0>!}/$R!w0%3R!wW2!sX'3!#Ga$Q3F!~04H!~0;!#O`'f!t^$!~&8E!~&@D!t8%!~#-I!~#&S!~#=F!~#E!#;m4e!~<7J!~>QOKO!#d1+!#4/-3S!~;=F!~;KFO3S3T!~;3TO!~;&3AO2!s$SQ!~0%f!xA$!~J+Q1@fKO1O2S3U!~,&K!~,&S3V!yl'UQ3V!yl3G!s^%!~<&!s[$!xm$GO2S3WO!~F;!s[,!s2$!~F7J!{A%J!tT&XO2S3Y!sH0I!sH%I!sH&ZO2S3[!tm/!tT%\Q3<!tU0U!#O{$4fF!~e7CO2Q2hO2S3]!ul$P!sx0!#O0+!~^&^!sK$AQ1!#D<&!~j5!sc+!#NI+!~^28!{T,9!~^G!#?11gO2S3_Q16fg!#=cC5O3S3`!wC%3`Q!wj1!sX+q!sX3a!u1$Q3a!~j4J!~j;6!~j+HO!~j;G!~j@!#5&%!~j-K!~j&b!~j=H!~jWg!~j7LfK!~nO!~j0!u@2E!u@13b!~|=H!~|KHO3S3c!~|3cO!~|'@O2!s$SQ!~]+L!~]&Q!#Z|/GfM!~L-M!~L+IO2S3dO!{w$e!y`-!~O,!s^,!s2$!#ZS&3!#Yb,2cfL!|/%L!#<q'g!sE0!$;U$f!$;T$S3!}[$!#Y~-5!tW%jQ!~j%!#=P-U!#>v$4fH!#ZA&3!#Nz$!tO$!~I%!sl+!#>H+!~C&m!sK$@Q!#>N'!~O5!#Z3%!{<$:!zo,;!#X%C3!#>n,!w0,!#H}-7O3S3o!}7&o!~@D!sU$!$6/%3pQ!w^'!#39'!~C8!s[$!$6+%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wh,3!#RH$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wh-!#ZF$!#I?GNfM!~AOOKS3y!~>;!#Aw%!~>+w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|#'B!zo%B!|F+|!s,%}O2!s$K!y11@!}g'6!s2&!#E7,!~@%!}p%!}W%!};%!|~%!|e5!|LM!{q7fiO2S3~Q16fi!{a-!{5%!yv%!xc=!#874iQ3yO5O4Q!wG+!vCOO2O2Q!#589N!#58,N!#@a8!#{\$f!#{[$S40O2S41Q!ve+!ui+JO2S42Q3X!w]0U!#A#$4fI!#@E,!#iE1DO2Q3?O2S4!~J0!y7-!#?`'!#@g$!w]<!#X2$!}m$;!}E,<!#@+G!#A+/!#4z08O3S4!#WO$Q44!#4zC!sU$!t@$4Q45Q3tO!#@<53s!sv%3s!#4f3M!#4f:9O3S46!#4f%KO2S47!#@19J!#4c?IO2O2S48!#4c/N!#4c$49!#4c<K!#VyVO!#4bPO!#tU+!#6T-49!#4K<K!#?cJKO3S4:!#4H14:O!#?c&]O2!s$O!#KP,GfOO1O2S4;!s8$!s5$Q47O2S4<!y?1@!sP%!#4S%OO!#V~14;Q4!#Io0!}c,O!}c-O!}c9N!|A%N!}c&=O2S4>!s~$!#~H/!yS%?Q3h!t90U!#L-$4fJ!}c-!#c`%!#A&&!#s\'!#?L$4!}A$3!#fm$!}S:!#Vm$!zW%<!z/,=!}MG!#KY$!u-+kO2S4AQ16fk!}=D!|<$!$;i%4B!wT$O!}=44!#cX$Q46!}=4N!}=;:!#JB'LO2S4C!}::K!}:@J!t;%!}7-O!}7&D!}7=L!#JEVk!}L7P!}NQ!#JE/!#3?-4D!}N=L!}NKLO3S4E!}N3EO!}N&43O2!s$SQ!}@+PO1Q4C!#J3/!|a,Q!|a-Q!|a+S4F!y;,2cfP!|d%P!#@8&4G!sE0!$5y$f!$5x$S4HO2S4I!zu0MO2S4JQ!#<'$K!sA-U!#J\$4fL!#IX&4LQ13Q!#Ui$!#aV'3OQ!#~-$!}'&MQ13Q!#;t$!#@=%!}74!#U:$!zH%>!y{,!$FZCS4NQ!#<?'1!#;U7;O3S4!$8f%4O!}>D!sU$!$ba%4P!|H&!v0$Q!uD%R!sb'!se+q!se3S!t<&S!}\4P!}\;<O3S4T!t=&NO2S4U!#I[,4!#[g$!#<a,!}b>L!tv%W!}e0Q!}e&X!}e=N!#I[,4!#[M$!#;yGRfQ!}WOOKS4!#{2;KO!#3n/4X!}f=!t}$S4[!}iGNO3S4\!}i3\!}i'2!#N~$4!#<@K!xn1@!}O'6!s2&!#;k0!sL&G!}u-!s2$Q!yh%Q13Q!}x%!}_%!}C%!}-%!|m5!|[M!|$7fmO2S4^Q16fm!{p-!{:%!y{%!xh=!#7R4mQ4ZO5O4Q!wL+4!#?{R!#4j1Q!#4K$Q!#4K%_O2S4`Q!v:+!u>+!|0$aQ4=!w+0U!#Iu$4fM!#>P-!uG$!#o%$!sf+!$3y+!#H{'!#>r$!vx;!s`+!#{-+!#b?1?!|{,@!#>jG!#{H/!#4b0!~l$b!yi%4b!#4bC!sU$c!yr%4cQ4UO!#>z6!$EF%4T!#4D3Q!#4D:=O3S4d!#4D%OO2S4e!#>}9N!#4A?MO!|n$f!#4A/R!#4A%g!#4A<O!#I9V!#4@Q!#I9,!#62-4g!#4%<O!#>iJOO3S4h!#3~2hO!#I9&=O2!s$M!#I7&!#>N+S!#I<$i!s=$!s5$Q1!|$$j!yB1@!sP%!#4O%S!#4O;S!#4O,SO1Q4e!sL-4iQ4j!sZ/2cfR!{s%R!}e&kO2S4l!sS$`!t&/!yQ%mQ4H!tB0U!#Iw$4fN!}e/!#X7$!#m{&3\Q!$-:$!#?2%!#We$!$2P,!}g6!#a],@!z,,A!#S^G!#z%0oO2S4oQ16f!#aJD!|:$!#aJ%4p!vZ1!sX+4d!wM%4d!};4!$I|:f>!#I7'PO!#lS:!$H_?f!#N8%!}2-S!}2&q!}2=P!#I4Vo!}G7T!}IQ!#I40!#3:,4q!}I=P!}IKPO3S4r!}I3rO!}I'NO2!s$SQ!}8+T!}8&!#I4+2cf!#6v$fT!#H^'s!y%,2cf!#D[$fS!|R&!w]$!$9t0QO2S4vQ!#;T$w!sA-U!#Ib$4fP!#H^'xQ1!#SE&!#k~'3jQ!#wj$!|R&yQ!#;W'!$7o-!|^/!#S/$!yr%B!yM,C!#H^DzQ!#;z3!#:z0?O3S4{!{m&{!|eD!sU$|!|e&|!{o&!v0$}!uD%~!sb'!se+q!se25!$u0$Q50!}'4T!}';@O3S5!#q2&RO2S5!}1-S5!t=%!#<-,!}4>!}l$S54!}70U!}7%55!}7=R!#H^,56!t?$!#;FGVfU!}%OOKS57!#H^:OO!#3@/55!}8=!t}$S58!};GRO3S59!};259!};+!{3%5:O!}4F!yS3@fU!#;3,U!#;3;U!#;3,UO1Q!yf%!sL-!#<V+!sQ,!s2$!#]a,!~&%!}f%!}Q%!}85!|~M!|K7fqO2S5;Q16fq!#I%-!{]$!zF%!y3=!#7G4qQ57O5O4Q!wo+!w+K!s$'!uj's!tt0!|1$<Q4k!va0U!#IG$4fQ!#=x,!#`q$!#kV'42Q!$,Z$!#jU+!#L^$!vO:13Q!$E<'!#HQ1C!|n,D!#HQG|Q!y'0k!~_3!$9A$Q5=!#4UC!sU$>!y<%5>Q52!sU/!sX'5!zV&51!#473U!#47:AO3S5?!#47%SO2S5@!#>B9R!#44?!#Wd$5A!#44/V!#44%B!#44<S!#HQVW!#43P!#HQ,!#5}-5B!#3t<S!#>-JSO3S5C!#3q2CO!#3q&iO2!s$K!#HO%2cfVO2S5DQ16fV!#=M$5E!y11@fW!#43,W!#43;W!#43,WO1Q5@O!#43:!sQ,!s2$!#jn05DQ5EO2S5!#SU0!$kS$fU!ts&GO2S5H!tR/!yh%IQ4t!tD0U!#IP$4fR!}n/!#W?$!#ka&4?Q!$+W$!#?<$5JQ1!#Ss'!}w:!#Wc$!zl%D!zD,E!}bH!$+n0sO2S5KQ16fs!}RD!|Q$!#c@$Q5L!w&2!}R+!%&b%5?!}R4V!}R;B!#Hh'TO!#Hh:S!}L@R!t8%!}I-W!}I&M!}I=T!#HhVs!}^7X!}`Q!#Hh/!#3Q-5M!}`=T!}`KTO3S5N!}`3NO!}`'gO2!s$SQ!}[%W!{f&O!#Hf/WO2Q5OO2S5!#<_0UO2S5QQ!|<%R!sA-U!#IA$4fT!#H=&5SQ1!#RK&!#jc'4JQ!$#h$!|#&TQ1!$'L1!|34!#R5$!yG%F!xz,G!#H=C5UQ!#;_-1!#:f4CO3S5V!{B&V!|:D!sU$!%KX%5!#X]$;!v0%X!uD%!$Cf'!se+q!se3Z!t<&Z!|X4X!|X;DO3S5[!t=&VO2S5\!#H=-!~Z%!#;r,!|a>!}A$S5^!|d0Y!|d&_!|d=V!#H=-!#We$!#;2GZfY!|VOOKS5a!#H=:SO!~m05_!|e=!t}$S5b!|hGVO3S5!$?m25!$?m'4>!vQ%dO!|aG!xj0@fY!#;-,Y!#;-;Y!#;-,YO1Q!yd%!sL-!#;-+!sQ,!s2$!#~v6X!t@$fX!#SX&5eQ13Q!}}%!}h%!}O5!}=M!|b7fuO2S5fQ16fu!|R-!{t%!z]%!yJ=!#734uQ5a!#HT$!x-'!wCI!s$,Q!#4c1!|B$gQ5E!vt0U!#>@$4fU!#=^-!#`0$!#jo&4aQ!$&b$!#Gs'!$5G-!vI5!tA+!$[++!#HU1G!}-,H!#_[G!$gn/!#4m0!~w$h!yx%5h!#4mC!sU$i!yV%5iQ5\!sU/!sX'5[!sv&[!#4O3Y!#4O:EO3S5j!#4O%WO2S5k!#>/9V!#4L?UO!zo$l!#4L/Z!#4L%m!#4L<W!#HUV[!#4KP!#HU-!#6=,5m!#44<W!#=sJWO3S5n!#412nO!#41&IO2!s$I!#HS+YO2S5oQ16fY!#=v%!$`Y/Q1@f[!#4K,[!#4K;[!#4K,[O1Q5kO!#4K:!sQ,!s2$!#4K6!#;D$fZ!tb&qO2S5!$|a&5oQ5pO2S5!#SC0!yf$tQ5O!tD0UfV!t:$fV!}s/!#Vi$!#j}&4mQ!$'R$!#?R%!sD%!$5Z,!}|5!#W5$!zj%H!zB,I!#HSG!$fA0wO2S5vQ16fw!}PD!|O$!$}K%5w!w&2!}P+j!wu%5j!}P4Z!}P;F!#HS'XO!#HS:W!}J@V!t8%!}G-[!}G&x!}G=X!#HSVw!}\7\!}^Q!#HS0!#3O,5x!}^=X!}^KXO3S5y!}^3yO!}^'GO2!s$S!{\$q!$WL-!}q%z!{r&{!xq-U!#=r$4fX!#H1'|Q13Q!#Ql$!#j6'4!z3$Q!{]+}Q1!$%u1!{i4!#QV$!x}%J!xX,K!#H1D~Q!#;B3!#:B0GO3S6!#h2%60!{pD!sU$!#3M%6!#h1&YO2S6!vM$S6!{z+!se+q!se3!$Hm%64!|64\!|6;HO3S65!t=&ZO2S66!#H1,67Q!|?/Y!|?@!#J%$6!$Gx0]!|B%6!$Gx=Z!#H1,6:Q1!#:fJ^f]!|4OOKS6;!#H1:!$d{%!u/'6!$H8=!t}$S6<!|FGZO3S6=!|F26=!|F+l!vQ%>O!|=E!xh0@f]!#:b,]!#:b;]!#:b,]O1Q6!sr3!#:b+!sQ,!s2$!#:b6\!t@$f\!#:b$6?O2S6!%&n0!#Ay$f[!sH&AO2S6BQ13Q!~,%!}l5!}ZM!}#7fyO2S6CQ16f!%6z+3Q!|9%!zz%!yg=!#7-4yQ6;O5O4Q!xK+!w`G!s$/Q!#4e1Y!vq$fY!#=A,!#_r$!#jF'5<Q!$%a$!#H6+!$4H,!v15!uq+!$eH+!#H61K!}3,L!#=TG!$qR,!#4r2!~|$!%,F%6!%,FD!sU$!%,F%6EQ66!sU/!sX'65!sv&5!#4T3]!#4T:IO3S6!%,F&[O2S6!%,F:Z!#4Q?!#93$6!%,F0^!#4Q%!%,F=[!#H6V_!#4PP!#H6,!#6B-6I!#49<!%JQJf[O3S6J!#462JO!#46&uO!{CF!%,9-!wJ$KQ6!$9d1@f_!#4F,_!#4F;_!#4F,_O1Q6!%,/<!sQ,!s2$!#4F6^!t@$f^!#UO&6L!sE0!&#q$f]!#4C%MO2S6!$=N&!u:$!tH0U!#Hy$4fZ!}k/!#VC$!#jC&5IQ!$&z$!#?O$6OQ1!#SG'!}t:!#Vg$!zb%L!z:,M!}XH!$p90{O2S6PQ16f!$%^D!|G$!%^^%6Q!w-2!}H+!%+^%6!%+^4^!}H;J!#H-'\O!#H-:[!}B@Z!t8%!}?-_!}?&R!}?=\!#H-V{!}T7`!}VQ!#H-/!#3G-6R!}V=\!}VK\O3S6S!}V3SO!}V'sO2!s$S!{A$?!#H-,U!#=V$4f\!#Gk&6!zR$!#Q+$!#\#'5QQ!#rz$!{B&UQ1!$$_1!{N4!#Pn$!xb%N!x=,O!#GkC6!$J:$!%_G<fKO3S6!%_-%6!%_-C!sU%!%_,%6X!z_&]O2S6!uh&ZQ!{b2!{;0!se$!#[M%6!#[M4`!{s;LO3S6\!t=&^O2S6]!#Gk-!wI%!#;',!{|>!|\$S6_!|#0a!|#&`!|#=^!#Gk-!%Y5$!#:CGbfa!{qOOKS6b!#Gk:[O!~006`!|$=!t}$S6c!|'G^O3S6d!|'3d!|''5!#8C%eO!{xC!xf0@fa!#:I,a!#:I;a!#:I,aO1Q6YO!#:I:!sQ,!s2$!#:I6`!t@$f`!#:&%fO2S6!%%a0_O2S6hQ16f_!sK&iO2S6!$HJ/!{9%kQ6!%>&%!~#5!}mM!}:7f}O2S6lQ16f}!#G~-!|L$!{5%!yz=!#6~4}Q6b!#G~$!x^'!wsE!s$1!uX'r!s+$!$wm&5gQ!$&J$!#G$'!#Jy%!um:!uU+!$cR+!#Gb1O!}&,P!#=0F!#=r$1!#4i7!~s$m!yx%6m!#4iC!sU$n!yV%6nQ6]O!#=@6!#NA$Q6\!#4K3a!#4K:MO3S6o!#4K%!yt$p!#=F9^!#4H?!t_$S6q!#4H/b!#4H%r!#4H<_!#GbVc!#4GP!#Gb-!#69,6r!#40<_!#=2J_O3S6s!#4,2sO!#4,&PO!{#G!#G`%U!#8m$tQ14f^Q1YO2S6!%cI1@fc!#4G,c!#4G;c!#4G,cO1Q6pO!#4G:!sQ,!s2$!#4G6!$[]$fb!#3z%vO2S6w!sH0aO2S6xQ16fa!sK&yO2S6z!tf/!yv%{Q6i!t,+6tQ6u!s4%!#Ua%!#RY'tQ!$&d$!#?P%!#Us$FQ!}~>!#V,$!zl%P!zD,Q!}bH!$nM/p+01@O2S6}Q16!s3$!}XD!|W$~!vg%6~!w62!}X+!%7U%6o!}X4b!}X;N!#Gr'`O!#Gr:_!}R@!#4u%!}O-c!}O%70!}O=`!#GrU!vH%!}g6d!}iQ!#Gu0!#3Z,70!}i=`!}iK`O3S71!}i27!{j$!}i$!#9tQO2O2Q!}j%_!}j$Q2^Q!#PQ$6!%aH&5zQ!#sy$!{3%7!#:,$!$#h-!{?4!#PE$!xM%R!x$,S!#G]C7!{6%!#:r/!#9r0OO3S7!#g4%7!%0{D!sU$!tC$4Q7!#g3&aO2S76!uD%7Q!{M2!z~0!se$!%sU$Q78!{^4d!{^;PO3S79!t=&bO2S7:!#G],7;Q!{g/a!{g@!%qc$7<!{j0e!{j&=!{j=b!#G],7!#=c$!#:>Gffe!{YOOKS7?!#G]:_O!}s07=!{h=!t}$S7@!{kGbO3S7A!{k3A!{k+r!vQ%BO!{^A!xd0@fe!#::,e!#::;e!#::,eO1Q76O!#:::!sQ,!s2$!#::6!$cd$fd!#Z~&7C!sE0c!sE%c!#:4$7DO2S7!$G_/!{1%FQ6y!tR0U!#H\$4f`!#[0,!~5/!}{M!}H7p+01BO2S7G!#9X%B!}>-!|`%!{I%!z6=!#6}7BQ7?O5O4Q!xu+!x2C!s$3!u['!#l&,15!$$0,!#Gu+!#Jp$!uw:!s`+!$bi+!#Gu1S!}B,T!#=9G!%&O=PO3S7!$2{$Q7H!#5%C!sU$!%Am$Q7IQ7!&IR77!&Pr%79!#4c3e!#4c:QO3S7J!#4c%cO2S7K!#=I9b!#4`?aO!{1$L!#4`/f!#4`%!$Hu=c!#GuVg!#4_P!#Gu,!#6Q-7!$H^=c!#=2JcO3S7!$H^27!$H^'6!{2FQ2^Q6hQ6!#dE/Q1@fg!#4K,g!#4K;g!#4K,gO1Q7KO!#4K:!sQ,!s2$!#4K6fO2S7OQ!%e1$FO2S7PO2S7Q!sK0!&fN$fe!sH&RO2S7!&pT&37Q7D!tN0U!#H\$4fb!#4G-jQ!#4M'13Q6KQ!#vg$!#?V%!#R~-!}l:!#Uj$!zZ%T!z2,!&@mG!$mR0p+01DO2S7U!#51%!#ryD!|E$!$4$$Q7V!w:2!}F+!%fy$Q7J!}F4f!}F;R!#Gc'dO!#Gc:c!}@@b!t8%!}=-g!}=&W!}==d!#GcYD!}U7h!}WQ!#Gc/!#3H-7W!}W=d!}WKdO3S7X!}W3XO!}W'!%b<V6hQ6f!}m$!#]^&6kQ!#qJ$!z~&YQ!#:0'!#P5%!{24!#P/$!x@%V!ws,W!#GVDZQ!#:S3!#9S0SO3S7!#fw%7[!{3D!sU$!#jl$Q7!#fv&eO2S7!#Xs$7^Q!{@2!zq0!se$_!t<&_!{Q4h!{Q;TO3S7`!t=&fO2S7a!#GV-!&@U$!#:_,!{Z>!%9Q$7c!{]0i!{]&d!{]=f!#GV-!#_n$!#9wGjfi!{LOOKS7f!#GV:cO!}f07d!{[=!t}$S7g!{^GfO3S7!%/|27!%/|'6!%@O$7!$fX?!xb1@fi!#:/,i!#:/;i!#:/,iO1Q7]O!#:/:!sQ,!s2$!#:/6!$LE$fh!#GT'!&E$0g!sE%g!#:%%kO2S7!#BU&3LQ7R!tH0U!#HK$4fd!#:%-zQ!#:/'!}oM!}<7p+0!tU%m!#9?%F!#GJ-!|T$!{=%!z&=!#6d7FQ7f!#GJ$!xi'7!$kXMO2O2Q!#k81!$#J+!#Fb'!#Gl-!uq5!s`+!$VU+!#GD1W!}0,X!#<rF!$kL-!#4o2!~y$!&|O%7n!#4oC!sU$o!y`%7oQ7a!sU/!#<|'!#nk$Q7`!#4Q3i!#4Q:UO3S7p!#4Q%gO2S7q!#=&9f!#4N?eO!zy$r!#4N/j!#4N%s!#4N<g!#GDVk!#4MP!#GD-!#6?,7s!#46<g!#<kJgO3S7t!#432tO!#43&jO!zvC2^Q6xQ6y!xk1@fk!#49,k!#49;k!#49,kO1Q7qO!#49:!sQ,!s2$!#496!$N6$fj!#3r%uO2S7v!sH0iO2S7wQ!%lR$!sK$xO2S7!u4'3_Q7!$~:2f!tD$ff!#4?,!#UE$!#hY'6{Q!#v=$!#?B%!#4]$LQ!}j>7!}N-X!z0,Y!}NH!$^r/p+01HO2S7{!#5%%!#QbD!|C$!%3S%7|!w:2!}D+p!x,%7p!}D4j!}D;V!#GB'hO!#GB:g!}>@f!t8%!};-k!};&}!};=h!#GBYH!}S7l!}UQ!#GB0!#3F,7}!}U=h!}UKhO3S7~!}U3~O!}U'!$sSV6xQ6v!$0v%7FQ!#pn$!zx%8!t]$!#~_$!#Of%!{+47!$8g,Z!wm,[!#G<C81Q!#:K3!#9K0WO3S8!xn$6Q82!{,D!sU$3!{,%8!z7'iO2S84!uD%5Q!{:2!zk0!se$!%gp%8!%gp4l!{K;XO3S87!t=&jO2S88!#G<,89Q!{T/i!{T@!|4$S8:!{W0m!{W%8;!{W=j!#G<,8!%nj$!#9oGnfm!{FOOKS8=!#G<:!z9$!u/,8;!{U=!t}$S8>!{XGjO3S8?!{X28?!{X+w!vQ%!#O{=!x`1@fm!#:#,m!#:#;m!#:#,mO1Q!yZ%!sL-!#:#+!sQ,!s2$!#:#6lO2S8AQ16fl!#9]$8BO2S8!#gn0k!te$fk!sH&DO2S8!#gn&3~Q7x!tN0U!#H7$4fh!#:#-SQ!#:,'!}sM!}@7p+01JO2S8F!#9=%!#Xa+3Q!|X%!{A%!z-=!#6b7JQ8=O5O4Q!xm+8!#U#Q!uO'z!uU?!u='!$UJ,!#F|1[!|p,\!#<TG!&gG/!#4W0!~a$!&[W$Q8G!#4WC!sU$!'O\%8HQ88!sU/!sX'8!';[%87!#493m!#49:YO3S8I!#49%kO2S8J!#<d9j!#46?iO!|c$K!#46/n!#46%L!#46<k!#F|Vo!#45P!#F|,!#6#-8L!#3v<k!#<MJkO3S8M!#3s2MO!#3s%7EO!zXA2^Q!&d>'^O2S8!zJ0Q1@fo!#4',o!#4';o!#4',oO1Q8JO!#4':!sQ,!s2$!#4'6!#NU$fn!#T?&8O!sE0!$81$fm!#3}%PO2S8!#gd&4AQ8!#gB2j!t>$fj!#3}-lQ!#4''!#gx$8NO2S8RQ13Q!$1=$!}e;!#Tn$!zS%\!z',]!}IG6!&cU,!#4`$LO2S8S!#4`%L!}?D!|>$!%4l$Q8T!w,2!}?+!&Nl$Q8I!}?4n!}?;Z!#Fw'lO!#Fw:k!}9@j!t8%!}6-o!}6&U!}6=l!#FwYL!}N7p!}PQ!#Fw/!#3A-8U!}P=l!}PKlO3S8V!}P3VO!}P'CO2!s$S!}a&d!}a&WQ2^Q!#}p$!#O5%!zv4!#O/$!x+%^!w_,_!#FiDXQ!#:83!#980[O3S8!'/3%8Y!zwD!sU$!$[-$Q8Z!z%&mO2S8[O!~A$\Q!{+2!z]0!se$!']8%8]!{=4p!{=;\O3S8!%%z$;fnO2S8_!#Fi-!$#e$!#:D,!{F>!$mP$8a!{I0q!{I&!&S'=n!#Fi-cQ1!#9\Jrfq!{8OOKS8d!#Fi:!$}{%!{G+!&Rr=!t}$S8e!{JGnO3S8f!{J3f!{J+!%Qb$8!#OJ;!x^1@fq!#9b,q!#9b;q!#9b,qO1Q!yX%!sL-!#9b+!sQ,!s2$!#9b6!#U{$fp!#9C%hO2S8i!sH0oO2S8jQ!%mS$!sK$kO2S8!#g%&4^Q8P!tN0Ufl!tD$fl!#9h-yQ!#9n'!#g_$!#z}$!#Qn%m!sD$!~'F!}P7p+01NO2S8n!#9?%N!#Fy-!|h$!{Q%!z>=!#6d7NQ8d!#Fy$!x}'8!#T^Q!uI'!uO:!u7'!$TT,!#Fs1_!|z,`!#<PG!$hX,!#4a2!~k$!$D\%8!%rgD!sU$!%rg%8pQ8_O!#<Z6!#i]$Q8^!#4C3q!#4C:]O3S8!$B`$;!yt%r!#<`9n!#4@?mO!yQ$s!#4@/r!#4@%t!#4@<o!#FsVs!#4?P!#Fs-!#61,8t!#4$<o!#<IJoO3S8u!#3}2uO!#3}&!&w/?Q2^Q7OQ7!%o@1@fs!#4',s!#4';s!#4',sO1Q8rO!#4':!sQ,!s2$!#4'6rO2S8vQ16fr!#3a%wO2S8x!sK0q!te$fq!sH&yO2S8!|L'4oQ8!#fm2!$Wy$fn!#4',!#TD$!#gK-!#u#$!#4'%{!sD$QQ!#G9'!}f5!#Qy$!zT%`!z+,a!}JH!#rw/p+01PO2S8|!#4[%P!}@D!|?$}!vk%8}!w:2!}@+!vF%Q8q!}@4r!}@;^!#Ft'pO!#Ft:o!}:@n!t8%!}7-s!}7&!'7o=p!#FtYP!}O7t!}QQ!#Ft0!#3B,8!'8^=p!}QKpO3S90!}Q29!vq$!}Q$!#qDC!s$5!}d$k!}m$!#Ns$!zf4!#Nt$!wt%b!wO,c!#FdC91Q!#:%3!#9%0_O3S9!xP$6Q9!#fOD!sU$!#fO%9!yq'qO2S9!#fO$9!#fO@!se$!#fO%9!#fO4t!{,;`O3S9!#fO&rO2S9!#fO-9!#fO0q!{6@!{n$S9!#fO0u!{9%9!#fO=r!#Fd,9!#fOMvfu!{$OOKS9!#fO;oO!}B09!#fO=!t}$S9!#fOGrO3S9!#fO29!#fO'7v!vQ%!#aK9!x\1@fu!#9],u!#9];u!#9],uO1Q9!#fK<!sQ,!s2$!#9]6t!t@$ft!#YF&9A!sE0!&`b$fs!#9W$9BO2S9!#fg&5;Q8!$O'2!#AJ$fp!#9W-!}K$!#f{-!#z?$!#9W$9DQ13Q!$/}$!}{A!}H7p+01RO2S9E!#9#%R!}>-!|`%!{I%9!#fWPRQ9!#fW$!xu+9!#fWR!uC&!uI4!u1'fdO2Q8W!v^&!}5$c!|e,d!#<'G!&2G-!#4L1!~V$!%+y%9F!#4LC!sU$G!yC%9GQ9!#fD79!#fD%9!#fD4u!#4-:aO3S9!%'$$;fsO2S9I!#<;9r!#4'?qO!yD$J!#4'/v!#4'%K!#4'<s!#FOVw!#4&P!#FO,!#5t-9K!#3k<s!#;|JsO3S9L!#3h2LO!#3h%8!#fD=Q2^Q7wQ7x!xe1@fw!#3n,w!#3n;w!#3n,wO1Q9IO!#3n:!sQ,!s2$!#3n6!'Ti$fv!#3n'M!sE0u!sE%u!#3n%NO2S9!#fX&5KQ9B!tH0Ufr!t>$fr!#3n-!|y$!#fl-!#t-$!#3n%PQ13Q!$/W$!#Sv%!#3z38!&DD,d!y|,!+6oG!$]{0p+01TO2S9Q!#4F%T!}8D!|7$!'=c%9R!w42!}8+!$Yj%9H!}84v!}8;b!#FG'tO!#FG:s!}2@!#Gz%!}/-w!}/&!'=c=t!#FGYT!}G7x!}IQ!#FG/!#3:-9!'=f=t!}IKtO3S9!'=f29!'=f'8!#f=V7wQ7u!}g$!z`4!#NA$!wn%f!wI,g!#FADUQ!#9l3!#8s0cO3S9!%y/%9!%y/D!sU$!%y/%9!%y/&uO2S9!%V+$9!%y/@!se$!%y/%9!%y/4x!{#;dO3S9!%y/&vO2S9!%y/-9!%y/0u!{0@!{h$S9!%y/0y!{3&!%y/=v!#FA-!%y/Mzfy!zzOOKS9!%y/;sO!}<09!%y/=!t}$S9!%y/GvO3S9!%y/29!%y/'8O!vQ%!%tj7!xZ1@fy!#9O,y!#9O;y!#9O,yO1Q9!%xw<!sQ,!s2$!#9O6x!t@$fx!#9O'e!sE0w!sE%w!#9O%fO2S9!%7J&5fQ9N!tH0U!#G6$4ft!#9O-!#e3$!#fS,!#yX$!#9O%h!sD$!#F#$!#YB$!}y:!}F7p+01VO2S9i!#8w%!}</!|^%!{G%9!%yqL!sm%9!%yt$!xs+9!%ytR!u=&!uC-!u''!$R4,!#ei1g!|d,h!#;|G!$ep,!#4K2!~U$!%mC%9j!#4KC!sU$k!yD%9kQ9!%xe79!$\E%9!%D>4y!#4,:eO3S9!%kJ$;fwO2S9m!#<49v!#4&?uO!yE$n!#4&/z!#4&%o!#4&<w!#F@V{!#4%P!#F@-!#5s,9o!#3j<w!#;uJwO3S9p!#3g2pO!#3g&!#ei;Q2^Q8AQ8!$%O/Q1@f{!#3m,{!#3m;{!#3m,{O1Q9mO!#3m:!sQ,!s2$!#3m6!'dF$fz!#3N%qO2S9r!sH0yO2S9sQ!%cE$!sK$!xH$!$kr&5vQ9f!tN0U!#G;$4fv!#3s,!#Sd$!#fC-!#sc$!#3s%!}D$!$-r$!#S^%!#4#3!#SX$!zP%h!z$,i!}FH!$xB/p+01XO2S9w!#4K%X!}<D!|;$x!vk%9x!w:2!}<+l!x,%9l!}<4z!}<;f!#FD'xO!#FD:w!}6@v!t8%!}3-{!}3&!+Sd<!t;$!#FDVX!}K7|!}MQ!#FD0!#3>,9!+T7<!u#4!}M<xO3S9z!}M3!{M$!}M$!$`1QO2O2!}d$P!}m$!zZ-!#N8$!wh%j!wC,k!#F>D!#n:$!$Y31!#8q-gO3S9|!yc&|!z[D!sU$!#mB%9!'l1$;!}m%~O2O2S:0!zh3!zA0gO3S:!#4$%:!&TM4|!zy;hO3S:!z8%;fzO2S:3!#F>,:4!{&0y!{&@!{b$S:5!{,0}!{,%:6!{,=z!#F>,:7!{0;!zp5~f}!ztOOKS:8!#F>:wO!}60:6!{'=!t}$S:9!{-GzO3S:!'@Q2:!'@Q'8!vQ&;!zm6!xX0@f}!#9M,}!#9M;}!#9M,}O1Q!yR%!sL-!#9M+!sQ,!s2$!#9M6!z{%f|!#F<&:<!sE0!&iz$f{!#9G$:=O2S:!%Q\&6CQ9!&TA2!#6x$fx!#9G-OQ!#9M'!#f3$!#y#$!#9G$:?Q13Q!$-T$!#Y7%!#9S3!}w%!}D7p+01ZO2S:@!#8o%!#O<+3Q!|\%!{E%!z2=!#6<7ZQ:8O5O4Q!xq+!x-7!s$?!u7'!#E6/!$0J$6fl!#F63k!|\,l!#;nG!$dg,!#4C2!~M$!+W_%:!+W_C!sU%!'Bs%:BQ:3O!#;x5:2!sv&2!#3}3}!#3}:iO3S:C!#3}%{O2S:D!#;~9z!#3z?yO!y?$E!#3z/~!#3z%!+V7<f{!#F6Up+01@!#3|P!#F9,!#5n-:!+VS<!th4!#3b;{O3S:!+V<2:!+V<'9!#[09Q2^Q8jQ8!&~g/Q1@!uT$!#3k+!s5&!#3n8!sR-4!s5,Q:DO!#3t9!sW1!s5'!#3z6~!tO$f~!#3z'H!sE0}!sE%}!#3z%IO2S:!&5o$3Q6PQ:!'5f2z!tA$fz!#3z-gQ!#4$'!#f?$!#sJ$!#3z%KQ13Q!$-H$!#Sb%!#4-3!#S\$!z]%l!z5,m!}SG8!#ea3\O2S:L!#4R%\!}ID!|H$!'85$Q:M!w:2!}I+!+ao%:!+ao3!|'%!}I7j!#FC'|O!#FC:{!}C@z!t8%!}@,!xV$!}C&N!}C=|!#FFY\!}[:A!}`T!#FL/!#3T-:N!}`=|!}`K|O3S:O!}`3OO!}`'!'|RV8jQ8h!~&$!z]$!#N:$!wk%n!zQ,o!#FFC:PQ!#:%3!#9%0kO3S:!'?~$Q:Q!z^D!sU$!#mA%:R!yh&}O2S:SO!|o$T!zk3!zD0!se$!+Y:%:U!z|3!xL$!{#;lO3S:V!t@&~O2S:W!#FI-X!{00}!{0@!'iR$:Y!{33B!{3&Z!{3=~!#FL-[!{6;!zv8C!t1$!{$UOKS:\!#FX:!+;P%!{7+Z!{7=!u1$S:]!{:G~O3S:^!{:3^!{:+!'A$$:_!zw4!xh0@!uh$!#9l0B!#9l>B!#9l0BO1Q!yn%!sR-!#9l/B!#9l0B!#9l7!w9$!tR$!yw&!#9r%`!sK3@!sK+!+C-$S:aO2S:!+U,&6lQ:I!tZ0U!#Gk$4f|!#9x-uQ!#9~'!#fh$!#yT$^O2S:cO2S:d!sG$AQ!#Yj+!#:/3!~P%!}u7p+0!sq%e!tz&^!#Fw-!}5$!{s%!z]=!#6m7^Q:\!#Fw$!y8'!xM5!s$AQ8!&2~0!$Q:+!#Fq1o!#4q+p!#<DG!$dW,!#4n2!~u$f!yx%:f!#4nC!sU$g!yJ%:gQ:!+-;7:!#tF%:V!#4P6B!#4P:mO3S:h!#4P$!ye&S:i!#<Z9~!#4P?!'8K$:j!#4P2C!#4P%k!#4P;!tG&!#F}WDp!#4U[!#G1-!#6V,:k!#4>;!tw7!#4>:!sR%3S:l!#4A2lO!#4A&!$Tq7Q2^Q8vQ8!$3t1@!ud$!#4G0D!#4G>D!#4G0DO1Q:iO!#4G=D!#4G0D!#4G;!#CQ$!xJ&!#4G%m!sK3B!sK+!'}7$S:nO2S:!'{,&6}Q:a!tZ0U!#H8$4f~!#4G,!#Tm$!#g<-!#tL$!#GA%p!sD$MQ!#Tg+!#4P3!#Ta$!{#%p!}{,q!}{H!#f^3`O2S:q!uO&`!}qD!|m$!$0K$Q:r!wF2!}q+!&kS%:h!}q7C!}q;n!#GD&p!#8z$!}k9!zE$!}n@!#Z/%!}k1D!}k&s!}k@A!#GMY`!~':Ep!~0_!#GY0!#46,:s!~0@A!~0NAO3S:!%@22:!%@2'9!%v\V8vQ9BQ2^Q!#OP$!zi%r!zi,s!#GYD!|-$8!$MT=oO3S:!+fN%:!+fND!sU$!&h%%:w!y},BO2S:!#aY%y!{-3!z\0!sh$!+X+%:z!{?7E!{?;pO3S:{!tC,CO2S:|!#G_-}!{H3B!{H?!xR'2S:~!{N3F!{N%;0!{N@C!#Gh,;1!{Q;!{98G!t4$p!{C`OKS;2!#Gt9p!#:1%!}x-;0!{U@!uC$S;!{XKCO3S;4!{X2;4!{X+!%vI$;5!{;2!y/0@!u{$!#:Z0F!#:Z>F!#:Z0FO1Q!z5%!sR-!#:Z/F!#:Z0F!#:Z;!+ti$!s0$!#:Z&;6!sK3D!sK+!+df%;7O2S;8!sN&7GQ:n!tZ0Up!#H~&4!s0$!#:`-JQ!#:f'!#hU$!#{9$!#:`$;!$ME$eQ!#[M+!#:l3!~u%!~B7p+01bO2S;:!t}&!'hg-!}W%!|:%!zs=!#7F7bQ;2O5O4Q!y<+!xN3!s$C!#4z/s!#4z+t!#<eG!$Gi1k!~{2;!+gc$Q;;!#4wC!sU$<!y1%;<Q:|O!#<o6!'XJ%:{!#4V6!+t6;qO3S;=!#4V+DO2S;>!#<u<C!#4SB!+t<$;?!#4S2!+t?%;@!#4S?D!#GhYHp!#4Ug!#Gt-!#6e,;@!#4;?D!#<jMDO3S;!&'[2;!&'[':!&h>5Q2^Q5fQ:c!y81@!un$!#4>0H!#4>>H!#4>0HO1Q;>O!#4>=H!#4>0H!#4>;!%=P$!s0$!#4>'B!sK3F!sK+!,&p$S;CO2S;!$-8$3Q7UQ;7O!#4>3!+r:$!s0$!#4>-bQ!#4D'!#hq$!#v0$!#4>%EQ13Q!$0y$!#Uk%!#4J3!#Ub$!~9%t!~9,u!~9G!#vW'!#4n'dO2S;!%Co&d!~/D!}'$!$Y0%;G!wL2!sX';!'U|%;=!~/7!+ph;r!#Gx-!,JA;p!#8e$!~%AC!tD%!}~1!+pk%;H!}~@E!#G{Yd!~>:Ip!~Ck!#H//!#4U-;H!~C@E!~CNEO3S;I!~C3IO!~C'<O2!s$S!#]e%v!{J$Q2^!zy&v!zy,w!#H0C;!|>$9!#Zs=sO3S;!,n9%;K!{-D!sU$!'R`%;L!z5,!~<$!#c1$;N!{>3!zl0!sh$!+5\%;O!{O7I!{O;tO3S;P!tC,GO2S;Q!#H0,;R!{X3F!{XC!|>$S;S!{[3J!{[&T!{[@G!#H0-U!{^;!{F8K!t4$p!{PlOKS;V!#H<=!+pz1;T!{b@!uO$S;W!{eJGO3S;!&#g2;!&#g':!+[5$;Y!{F0!y90@!v,$!#:z0J!#:z>J!#:z0JO1Q!z?%!sR-!#:z/J!#:z0J!#:z;!%F;$!s0$!#:z'Z!sK3H!sK+!+z;$S;[O2S;!%?'&7mQ;CO!#:z3!&{o$!s0$!#:z-oQ!#;$'!#is$!#}0$!#:z%]!sD$<Q!#\F+!#;-3!#\@$!~L7p+01f!tz+!#f4-!}^%!|A%!zz=!#7Z7fQ;V!#H7$!y7'!xI1!s$E!tz'!,#L1k!~L3!%53%;^!#4HC!sU$_!xP%;_Q;QO!#<P6!&a=$Q;P!#4#6!+oD;uO3S;`!#4#+HO2S;a!#<V<G!#3|B!yl&b!#3|2!+oY%;c!#3|?H!#GYYLp!#3~s!#Ge,!#6B-;c!#3d?H!#<HMHO3S;!&ly2;!&ly':b!yq42^!#rq+!yn6!x;$!,|\%;e!ynD!sU$!%to$Q;fQ;!&CK$;g!yq4!%|i%;`!yq7K!yq;vO3S;!#o0,IO2S;!#o0,S;j!yt3H!ytCG!tq%k!yt3L!yt&l!yt@I!#:r-m!ywPMp!y|wOKS;n!y},!|C-;l!y}@!u@$S;o!z$JIO3S;!$W%2;!$W%':!&Vo$;q!z%-!yL0@!ut$!#:a0L!#:a>L!#:a0LO1!yu&!sR-!#:a/L!#:a0L!#:a;!#CW$!s0$!#:a'r!sK3J!sK+!,&V%;sO2S;!,MT&7{Q;[O!#:a3!#L3$!s0$!#:a,!#\S$!#p5-!#}t'!#:d%u!sG$HQ!#\J+!#:p3!#\D$!#Fe$x!#Fe+y!#N`G!~P0p+01h!uU+!'[4-!}o%!|c%!{D=!#;<7hQ;n!#;<$!yh'!xz/!s$G!#4F?!~h$!#ib%;!#ibD!sU$!#ib%;wQ;!#qZ7;!#qZ%;!#qZ7!+x7;wO3S;x!#4C+JO2S;y!#;6<I!#4@B!#D-%z!#4@2!+x@%;{!#4@?J!#;6YNp!#4By!#;<-!#6d,;{!#4=?J!#;<MJO3S;|!#4:2|O!#4:&o!yo22^Q9sQ9t!yF1@p+01N!#4@0N!#4@>N!#4@0NO1Q;yO!#4@=N!#4@0N!#4@;M!}D+!,rE&S;}!sK3L!sK+!,+D$S;~O2S<!vM%3Q8FQ;sO!#4@3!&[9$!s0$!#4@-DQ!#4F'!#is$!t$%!+um&S<1Q13Q!$3a$!#\L%!#4L3!#\F$!#4@$z!#4@+{!#4@G!&SF3j!uU+!$ngDwO3S<!sH$4Q<2!wL2!~=+!$u,$Q;x!~=7!+uf;x!#[w-KO!#[w=J!~7C!%,V%!~41!+ui%<3!~4@K!#[wYj!~L:!z?%p!~Qx!#\10!#4u,<3!~Q@K!~QNKO3S<!#t`2<!#t`':mO2!s$S!~r$!'^o/!#9i0yO3S<!{0$6Q<!'Mr&S<6!zU=!sX$7!zU&7!y\,LO2S<8!se%9!ze3!z;0!sh$!,hU$Q<:!zv7O!zv;zO3S<;!tC,MO2S<<!#GR,<=!{#3L!{#C!{e$S<>!{&3P!{&&?!{&@M!#GR,<@!{,;!zm8Q!t4$p!zw~OKS<A!#[X=!+vI1<?!{1@!ua$S<B!{4JMO3S<!+;42<!+;4';!&y\$<D!zi+!yG0@p+01P!#:W0P!#:W>P!#:W0PO1Q<8O!#:W=P!#:W0P!#:W;!#c1$!s0$!#:W&<E!sK3N!sK+!,#%%<!s'$!'{`&8SQ;~O!#:W3KO!#:W&K!#:W-\Q!#:]'!#p4$!t$%!+E<&S<!#:E$mQ!#\%+!#:c3!#[{$!#:W$|!#:W+}!#:WF:!':@/p+01l!uU+!$w2+3Q!~G%!}&%!{c=!#7j7lQ<AO5O4Q!yf+!xx,!s$IQ!#4T>zO3S<!&rh%<IQ<<O!#<'5<!#|}%<;!#436!+uv;{O3S<J!#43+NO2S<K!#<1<M!#40B!&\S$<L!#402!+v#%<M!#40?N!#GBYRp!#42~!#42%!#GN,!#6`-<M!#3p?N!#;{MNO3S<!&sa2<!&sa';!yl0Q!,3?+k!x@3OO2S<P!x~$!#nS$!yt1@p+01R!#4?0R!#4?>R!#4?0RO1Q<!&s{;!sW1!s5'!#4?9Q!}C+Q!#4?'Q!sK3P!sK+!,&\$S<RO2S<!%8d&8nQ<FO!#4?3!$cT$!s0$!#4?-tQ!#4E'!#iQ$!t$%!+tb&S<T!sG$!}G$!#U_%!#4K3;!'UG,~!{N0!+tRG!#~7'!#4B'n!uX+!&^:D!xP$!+4/$Q<U!wO2!~n+!&t8%<J!~n7!+tH;|!#Gs-OO!#Gs=N!~hC!#n}%!~e1!+tK%<V!~e@O!#GsYn!~}:!#3&~!#3&-!#H#/!#5Z-<V!#3&?O!#3&MOO3S<W!#3&2WO!#3&&!'/qQO2O2Q!#31$!#3M/!xw$!,dW&!zE8}O3S<!'\Y%<X!yL,PO2S<!|}$S<!'\\@!sh$!%?D%<[!zf7S!zf;~O3S<\!tC,QO!+gn-<]!zl3P!zlC!%I%$<^!zo3T!zo&_!zo@Q!#G`-!%LZLp+0!#4Y$Tp!zd~!zd/OKS<a!#Gl=!#7J%!zv+_!zv@!um$S<b!zyJQO3S<!%MM2<!%MM';Z!wJ%!%HC%!yN1@p+01T!#:Q0T!#:Q>T!#:Q0TO1Q<YO!#:Q=T!#:Q0T!#:Q;!+s`$!s0$!#:Q'e!sK3R!sK+!+}\%<fO2S<!#d`&8|Q<!&tW1p!#Hm&4!s0$!#:Q,!#[y$!#iA-!t$%!+DQ&S<h!sG$BQ!#[p+!#:]3!#[g$!{w+A!{L0B!#:TG!->e-5p+020!u['2!+1U-!~T%!}:%<!%NAO20Q<!%NA$!yj+<!%NAR!#3z4<!'[z%<\!#3i6!+tY:p+!$a1$<i!#3l+RO2S<j!#;Z<Q!#3lB!+tb$<!#tz3!+te%<!#tz@R!#GDYVp!#3n~!#3n5!#GP-!#6P,<!#u7@R!#;LMRO3S<m!#3Q2mO!#3Q&t!y$-!#GN+o!xM6nO2S<oQ14Q<nQ<jO2S<!+Fn2p+01V!#4%0V!#4%>V!#4%0VO1!t#$O!#4%;V!#4%0V!#4%;U!}#'1U!#4%'q!sK3TO2S<r!sN&!,%U$S<sO2S<!#3H&9EQ<!%Mn1p!#HZ&4!s0$!#4+-GQ!#42'!#i,$!t$%!+sa&S<uQ13Q!$2s$!#UE%!#483!#U<$!|7+C!{d0!+s[G:!,dJ/p+0!-tJ$6!s0$!#GZ0<oQ<pO!#G94i!x0%<i!~f7U!~f>A!#G<-SO2S<v!~c=R!~cC!$1B%!~`1!+s9%<w!~`@S!#G?X22!~x:Wp!~}~!~}:!#GK0!#5a,<w!~}@S!~}NSO3S<x!~}3xO!~}'rO2!s$SQ!#3'$!#3J2AO3Q<v!#GN+!~h+!yY2BO3S<!-LV%<y!z?7W!z?>C!z?/UO!#Fj/z!z?3T!z?C!%/X$<{!zB3X!zB&|!zB@U!#Fj-}!zE;!z,8Y!t4$p!z7~!z75OKS<~!#Fp=!+s11<|!zC@!us$S=0!zFJUO3S=!'e^2=1!zF+!$|]$=!yw%1!#9k3X!#9k0X!#9k>X!#9k0!sR$!yH'TO2S=3O!#9x=X!#9x0X!#9x;WO2S=4!#8Q%!+r_%=5O2S=!$eW3!%$[$!s0$!sN&7O2S=!#zb&9QQ<!#{F5!-lc$!s0$!#9{-SQ!#:%'!#hQ$!t$%!+CD&S=9Q13Q!$25$!#[%%!#:/3<!'#P+p!$EK$!{c-F!#9{F!#|o'!#9{'4!u['2!'h4Cp!~e&=:!w1%=:Q!w[,!}}%!|^=!#7}74Q<~O5O4Q!zO+=!#4vC!s$1Q!#3E4U!#3EB!+rh$=;!#3E2!+rk%=<!#3E?V!#FCYZp!#3G~!#3G8!#FF-!#6+,=<!#3&?V!#:GMVO3S=!+R>2=!+R>'<!+[^'!#Y~0!#8m1DO3S=>!#31$=>!#{@&=?!xF0Y!#9V=E!#9V-WO!#9V'S=!'dQ/!#46%Z!#4E0Z!#4E>Z!#4E0Z!#4E-VO2S=AO!#4E=Z!#4E0Z!#4E;YO2S=B!~s&!+i-%=CO2S=D!sQ3XO2S=!&@J&!+uB$S=!s'$!#3d&9iQ=!$ea5U!#4H'!+rU-!#U%$!#hZ-!t$%!+rX&S=!#tq$!~8$!#Tx%!#4T3<!%Ny+p!$?2$!|f-!+rKG;!u^-!#4H$6!#4H'6!#4HF!yZ$!#sl%=IQ!w^0=?Q=@O!#Fh3V!#30B!,^/%!#3,0!+qL%=J!#3,?W!#FhY6!#3E9[p!#3J~!#3J8!#Fh/!#6--=J!#3G?W!#3GMWO3S=!-Wl2=!-Wl'<!'#XA!s$7Q!#3?1Z!#3?=FO3S=!$d$,!|k$M!#3E&Q2^!sp0X!yGCWO!|@$N!yJ3\!yJ&O!yJ@Y!#Ep,=P!yM;!y58]!t4$p!y?~!y?5OKS=Q!#Ep=!+pN1=O!yK@!us$S=R!yNJYO3S=!+MG2=!+MG'<!&s2$=TO!#En6\!#8O0\!#8O>\!#8O0\O1Q=!$bx?\!#8B0\!#8B;[O2S=!$+~&!+d`%=VO2S=W!sQ3ZO2S=X!sQ&!+y9%=YO2S=!#ad&9wQ=!#y:5!&<h$!s0$!#8B-tQ!#8H'!#fK$!t$%!+AF&S=[!sG$EQ!#F3'!#8N4<!#y:+p!$C4$!{W-J!#8BG\!t}-5p+0!/Kh$6!s0$!#8BF!}t$!'fE%=\!w^2!s['=!$E^$Q=L!#Ql6[!~{>G!#?<-!v[$!#Y&-!}X=!#8#78Q=Q!#Fj$!{I'=TO2!s$OQ!~rR^p!~w~!~w:!#EH,!#5\4!+ri$!~d@Z!#91MZO3S=!/-o2=!/-o'<!%K_%!#dn,!xN2HO3S=^O2S=_!y7$!$he$S=!+6V1@p+01^!#390^!#39>^!#390^!#Db-!~$$!$[]?^!#3F0^!#3F;]O2S=b!}q&!+cc%=cO2S=d!sQ3\!|f'1!+qr%=eO2S=!,:&&:@Q=YO!#3C3!+n{$!s0$!#3C,!#R_$!#eb-!t$%!+o%&S=!#E$$QQ!#E-'!#3O4=!$[c+p!$;x$!y>-!+ntG;!$R|/p+02:!u['2:!#3CF!xl$!'Iy$Q=hQ!w[13Q=_Q=`O!#330]!#33=IO3S=!#pz,!/:E;!xt$!#?/B!w4&!|N1!+nf%=j!#?+?[!#EPY:!#3M9_p!#3R~!#3R8!#EP/!v<5X!v<1=j!#3Z?[!#3ZM[O3S=k!#3Z2kO!#3Z&!%M1V!#3d%i!$,f+!#7hJap+01`p!wK~!wK5OKS=l!wB>!+k|3p!%VC$!zX$m!wO@]!#Ci$n!#Fa&o!wUD]O3S=!$l32=!$l3'<!&f`$=!-j2/!#7H%`!#7W0`!#7W>`!#7W0`!#7W-\O2S=!'&t;!sd1!s5'!#7W9!'~p$!s0$!tZ4!sH%^O2S=s!sK&!+t}$S=!vx$!$\m&:LQ=!-zy1p!{J%!#7Q%[!#7Q-GQ!#7W'!#c8$!t$%!+=?&S=vQ13Q!$++$<!#7]9=!#uQ0M!xg0N!#7QF!#vz'!#7Q'<!v$'2<!#7QFJO3S=!$j<%=wQ=!''77!#772!s[$!$_9%=!$_97_!#7u=K!#D&-]O!#7r=\!#7rB!+j41=m!#7e?]!#7eY<Q=l!#E6$!|n&Q=!$o6R!}GF^O3S=!,=^2=!,=^'=!$TT$2^!slA_O3S=zO3S={!so1!&Dy'=6O2S=!,pV1!~#$b!~61b!~6?b!~61b!~6/!|y$!,wB;!sd1!s5'!~6:a!{4'1a!~6:`O2S=~!sK&!+lj%>0O2S>!+k=&:eQ=!&=01!x|&!~6&]!~6/ZQ!~<+!#`~$!t$%!+j$$S>2O2S>!}1%qQ!#C3'!~E5!#OM$!{0+O!~90!+ivG<!-A6/p+0!/op%!s0$!~9GLO3S>4!w-%>4Q!wX1!~9;!s[$!$cp%>5!~97a!~9>M!~9/_O!~9>^!~9C!+1^%!#;S0!+j1%>6!~F@_!~FZ>!#>j9!y~$bp!#>t~!#>t3!#C,A\!v<1>6!#>\?!v/2={Q=|O2!s$QQ!#3W1!#4'6`O3O!#3l&G!#4[%!sV?aO3S>7!sY&S>8Q!#kY-!#4E'd!#4E0d!#4E>d!#4E0d!#4E-`O2S>9O!#4E=d!#4E0d!#4E;!+Xe$!s0$!#4E9b!sH+!+le%>:!sK+:qQ>0O!#4?3!%<B$!s0$!#4?-fQ!#4E'!#\{$!s}%!+5J-!#|O$!#PL%!#4E3!#PC$!}0+Q!|`0R!#49G!&jC22!&,,'2@!#49FNO3S>!0$d%>;Q!wL1!#49:!s[$!#@]$Q><!#496c!#49=O!#49-aO!#49=`!#49B!+a{1!vW%d!#49%=!#49?a!#49Y@!#499e!tI$p!#4C~!#4C3!#49A^!v<1>=!#49?a!#P@9>7!z%%!~c$O2!s$S!s^$ZQ2^Q=UQ=V!yn1@p+01f!#3L0f!#3L>f!#3L0f!#3L-bO2S>!%`j?f!#3L0f!#3L;e!|S'1e!#3L9d!sH+!+ew$S>!$eG+;:Q!#3Z,!#3L'aO!#3L&a!#3L-uQ!#3R'!#]+$!s}%!+bp-!#6{$!#LG%!#3X3=!&BN+p!$0P$!{s-!+b`G<!%9022!&+2'2B!#3LFPO3S>@!vz%>@Q>!%`j7!~f3!s[$!&UV%>A!#3L6e!#3L=Q!#3L-cO!#3L=b!#3LB!#^C%!#3L0!+bs%>B!#3L?c!#3LYB!#3L9g!tI$p!#3V~!#3V3!#3LA`!v<1>B!#3L?c!#\fMcO3S>!$|O2>!$|O'=WO2!s$SQ=UQ=eg00WVS>D!z:-@p+01hO1O2S>E!#3s+h!#3s%S>FO!#3v6!sX&G!#3y+h!#3y-dO2S>HO2S>IO2S>!$lP-!#4#/!sm&K!#4&+h!#4&%S>LO2S>!'=;/p+01gO2S>N!~j&!+Qm%>OO2S>P!sQ3fO2S>!#X4&!+ee%>RO2S>!#>[&;FQ>?O2S>T!to-U!wu&S>U!#4E%cQ1YO2S>VO2S>WQ13Q!#Nh$!#Y~-!t4%!+/?$S>XO2S>Y!sJ$!sV$!#Nb%!#4]3!#NV$!}H+U!|x0V!#4QBS>!$0>$!#is3DO2S>[!#4W%!+ed$S>\O2S>!-:?/!#4]3RO3S>!u7$_Q14Q>^Q!x3%`O2S>!/vD'!#4f:!sd$bO2S>cQ16Q>!%}Q$S>!x{$e!#4%/g!#4o%S>f!#4r6S!#4r-!+Oc$>!+Ti%S>hO2S>!&Ez$!sx-d!#4{%S>j!}h<!+[q1!w+%h!#4~%!&Bk@eO2O3S>l!tS'!%J=O2D!#5+9!tO%p!#56~!#563!#5+$S>n!vE<!+ix1>!&D+@!v8&!%Lf%S>!$[v$!#55>eO3S>qO3S>!%Q-$!#58'q!#58%S>sQ=!yL$!w`$uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2Q>DQ>EQ>Fp!#j#'O4!s;$JQ?;!s/$GQ>!#{&-!sD%MQ?:!s/$KQ>!s]$!$Aj%!sD%PQ?9!s/$NQ>Op!$aM%!sA%SQ?8!s/$QQ>Rf{fz!s>&TQ?7Q>D!#4Q$fwfv!s>&WQ?6!s/$UQ>Vfsfr!s>&1Q?5Q>DQ=~Q>0fofn!s>%=uQ?!s/%sQ=tfkfj!sV&YQ?3Q>DQ:LQ>Xfgff!sV&WQ?!u{$=UQ=Vfcfb!s>&ZQ?1!s/$XQ=Yf_f^!s>&DQ?0!s/$BQ=Cf[fZ!s>&GQ>~!s/$EQ=FfWfV!s>&6Q>}!s/$4Q=5fSfR!t^&3Q>|Q>DQ9iQ>2fOfN!s>&ZQ>{fMQ>DQ<tQ>z!s/$rQ<sfIfH!sI&]Q>y!s/$[Q>!{w$!#W;$!sD&aQ>x!s/$_Q>`fAf@!s>&iQ>w!s/$eQ>h!s/$cQ>df9f8O4Q>ff=f0O1Q>gf0i223H50pB2122i233H48pB0123!sq&mQ>vQ>jf<!sY%lf!sR&!sK%!sI$pQ>uQ>nf8!sI%o!sI6rQ>tf!x2$!{e$f!s<$=bQ=cf1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/Se$!0-V31QfFO!#nu$QfE!s0%!0-^-1Qf?!sF+=!sF&!#As$Qf:!s@+9!s0+8!s0+7!s0+6!s^&s!s+$!#Fl$Qf3!s<%!0-b:3;!s+$3!s+$4Q1Qf<O!0?BU!%$Z,15!0Qq8Q39O4S?<O1S?!&6e%?=!#ZI8Q!sL%>!#Uh$?!%A/$!0Eu7!sz%?O2S?!-_U;!st&!&H4$Q?A!#ZS-!0Q#7!s{%B!vw'!0Q#639!0K&3?!-\d%??!uK5!0Q#7!t5%!&<[$Q?!0/p/!0Q#7!tB-!0Q#7!tb6!0Q#5!tD%!-#E%?!-k?/!0Q#7!tD1`!sFBa!sFBb!sFBc!uLHd!uL:!&Nb$Q?E!uL/!#I5$g!sY8!#LQ'!sZ$!#^$D!0Q#8!tq7!%:v,!0Nz6!t~%FO3S?!+Yy%?!+YyCQ!sV%!+Yz%?HQ?!-d+7!#P4-!sY&!+Os%?!+Os3Q?!&lO:!0djIdQ3JO5S?J!0PT@?JO4S?!%dW;!|B$!#_K<!0PT6!t@$!#Q^1!~&7?JO!0PT%?!+[J<Q?!%bE13:!tW:{!tWF?!+Zt<!t74!#Oh;!0P?6!y~$3S?!+[32?!+[3'!0P?8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZpPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;94!~y72f3O5O4ei2~2H!#AX$~!s+$1i301!s7$!#I0%}o").
Qed.

Lemma gz_ok_pos_c3 : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof. ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#1=9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g00_JS10p,3ptrp,2DSp,2ISO3g0000S11g00`gS12!sH3f1O4g000NS1!sR$iS14g00RWS15g00h9S16O1f1O2Q14f1Q16O2O2Q!t95Q13!s%$4g001ES17g00bHS18g00ceS19!tH40O4S1:O1S1;O2g001cS1<Q1;g002?S1=g002\S1>g003:S1?g003_S1@O1O1S1AQ!s@$4DS1BQ!s%,!sD$!sH%CO1O2S1D!u#%!tl&Q!tg$e?S1EQ!tK%F!uQ$Q1Fg004iS1GQ1Ag00f\S1H!u&9IO2S1J!s}25Q16O1g00i\S1K!t&&L!t&&L!vV+3g00k8S1Mg00lZS1N!t19OO1!t#$Mg00n7S1P!sM7!sJ&!uM&Q1IO2Q1<Q1IQ!uk4>Q1?!s%'!vA&S1QO1S1Rg00oRS1S!tW9T!u8&T!sj1!s%5BQ1CO1S1U!wG'!s$/S1V!t_+Mg010oS1W!uI>Mg012NS1X!umEg013jS1Y!u59Z!v1&ZQ1=Q!yJ$Q!tp$2S1[!t`05HS1\!t`B6dS1]!sJB8AS1^!sJB9_S1_!sJB;@S1`!utH<^S1a!ut9b!ut&bQ!ud+g00Q2S1cQ11g01>;S1d!sb7g00P2S1e!sM%?XS1f!sm$7O2!z%$>!y]$n010!s#$20000O3!u4+@5S1g!u4HAQS1h!sJ,g01BmS1i!uF9jO3S1k!uK&k!xA-!zA%Q!z%%lO1S1mO2S1n!~Y51DJS1o!t#,Q!s{%p!{M&pQ!~71!s^,EgS1q!s^4r!t[&rQ!t;%g01GDS1sQ!w$$Q1Og01G]S1tO3O1!sr$!sj0!u^51O4O3Q1G!uP$H!sE7S1uO2O2pB1000!tx&!t>+IQ17!t9%!xP&I;S1v!s1%JVS1w!sx%g01L3S1x!tM8!uu$GQ!xk$Q1fQ!#4R51O4Q1tO2S1y!xz'Q1A!x}1Q!tv$3!tv%!z8$1MNS1z!xI7!u5'v!s+$!ts,NlS1{!tsFy!xw'!zS4!tT6PHS1|!s]$!zK%<Q17f!vh$<f0!#5=0l!#4q'2O2i201cpB0120S1}g01PiS1~!tz'0AAS20Q11O1g01QFS21!{g83S22!|8&<!ug&2!uC$mO2!|K%RcS23!|K9O2!s$S!{+/Q18Q!#<v4g01\WS24!t@44f1O5S25O4S26O1S2!~[$<Q27!#9V47Q1EQ!sL%8!|Y%28!{+<Q!sz%9O2S2:O!#<56Q1K!st&;!st&;!#<0+Q1M!zR6!s{&<!#6B&Q!#;z4!sI$!#;{129!uK&9!uK5RQ!#;\4!t5&=!te&=Q!#:x-Q!#:s4!tB/MQ!#:o4!tb7!#:k4!tD&>!tz&>Q!#:\-Q!#:W4!tD2]!sFB^!sFB_!sFB`!uLHa!uL:?!uL&?!uL/!~n%d!sY8!#4I+2?!#:1HQ!#:+4!tq8!#:$,!#7C5!t~&@O3S2A!u'&AQ!#9\4Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4C!t1&C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g01U_!#;L$g01W;!u'1O2S2H!sD,[S2I!sG%O1Q!s1-1!s%Hg01Y9Q2HO!s0$[!uF,O!#:=H[:S2J!{'4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2!x,$!#;=8O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg00X1S2^!zZ-8fGO1!zL%!s2%!#6&%S2_!{'1E!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<-!sQ+DO1S2bfF!tX$fF!tS+c!sM,2bfE!sE%E!sE$S2dO2S2e!tu/!t\%fQ1<fC!sK&gO2S2h!sK-Rf!#ER$fB!#8/%S2i!t40!#HN$f?!tS+j!sE0=!sE%=!sE+k!tP0;!sE%;!#5H%S2l!sd0:!sE%:!sd+m!sE0!#N<$f!#N;&S2n!sE08!sE%8!sE+o!sE0!#QG$f!#QF&S2p!sE06!sE%6!sE+q!u005!sE%5!u0+r!sB$cQ11f!#7?+f5!#7>BS2s!tE03!s~%3!tE+t!tE/!#7@/f1O3S2u!sW$Q2u!#5t%S2v!sX1o!sX3w!x@$Q2wQ!zI'x!sX'!s[+q!s[3y!t5&y!#7'2fF!#7&9f2O3S2z!{`&!yu${!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$mO2S34!y$,<!y$%<!y$'35!s,%!~w$!s$KQ13Q!#4S$!#3~5fc!y$$fc!#3t%S37!sP$c!s+$e!s+$!~s$!~Z%!~A%!~$%!}g%!}N%!}5%!|t%!|[%!|B%!|%%!{N%!{5%!za%!z5%!xv%!wc=!#Q74cQ2ZO5S38O4S39Q!w:'S3:Q!v3QO2Q!#7_4H!#7_,HO1Q2{O!#7#3!#7R%!sQ,!s2$!#7R32bfG!x'%G!#6^$3;O2S3<!um$!#7S,17!|,$3=Q1<fD!sQ&>!tC0RfC!wj%C!#H7-!t4'@!t4%@!y9+?!sE0!#[@$f>!sE+@!tJ0!yw,!#4y$3A!sd0!#7J+!sd&BQ!xa>!s|+!#6>+!#FK0f5!}x,6!#F4G!tW'4!sx%4!tW&!t</!#5n0!|i$!#XO%3C!#EoB!sU%D!v}$Q3D!x_2!sX'2z!sv%2z!#5W3G!#5W:3O3S3E!#5W%EO2S3F!#DE8fD!#5T?C!w>%G!#5T/H!#5T$3H!#5T<!#X1E!#G:4I!#G<POKS3I!#6>'!#7H-3H!#6+<!#XMJfEO3S3J!#Cx13JO!#Cx%2kO2!s$QQ2^!}|-feO2S3KQ14fe!}u$S3L!y?18fI!#Cy,I!#Cy'!sL1E!sL'4!s2&Q3F!sL-3KQ3LO!}j1H!{4%H!|e+M!sP$<!t#/!yK%NQ2d!t?0Rf!zl%fD!~k7!#b;$fA!t#+OQ1!#7[&!t#+!#Bv+!~R&P!tL$5!s+$!~?:!sc+!#Ap+!~926!z],7!~9P!#B++!~9B!|a$Q!wV%3Q!~9D!sU$R!w_%3R!w[1!sX+3!#GP$Q3E!~94H!~9;!#Ok'f!sy$!~38E!~3@!u_&!~0-I!~0&S!~0=F!~0E!#;v4e!~E7J!~GQOKO!#d<+!#48-3S!~D=F!~DKFO3S3T!~D3TO!~D&3@O2!s$SQ!~4%f!~4$!~S'!~-$KO1O2S3U!~1&K!~1&S3V!y+&3UQ3V!yl3E!s^%!~@&K!#O8'GO2S3WO!zD1!#3c%g!sV$fg!#>W6J!{X%J!tJ&XO2S3Y!sH0!$0_$f!$0^$S3ZO2S3[!tc/!tJ%\Q3;!tK0R!#P#$4fF!~|7CO2Q2gO2S3]!ub$O!sx0!#O4+!~u&^!sK$@Q1!#Cw&!#3%4!sc+!#NM+!~u28!{J,9!~uG!#?00!~_15O3S3_!t8$Q3_!~_D!sU$`!w~%3`Q!wp1!sX+q!sX3a!t/&a!~p4J!~p;6!~p+HO!~p;G!~p@!#4K%!~p-K!~p&b!~p=H!~pWg!~p7LfK!~tO!~p0!u@2E!u@13b!#3&<H!#3&JHO3S3c!#3&2cO!#3&&?O2!s$SQ!~c+L!~c&Q!#[5/EfM!~R-M!~R+IO2S3dO!|/$!#YH-!#J8+!s^,!s2$!~_7L!|<%L!#=='f!sE0K!sE%K!~\&!}h$!#Z7-7!tT%iQ!~w%!#=t-R!#?B$4fH!#ZR&3!#Nj$!tz$!~V%!sl+!#>l+!~P&l!sK$?Q!#>r'!~\5!#ZD%!{9$:!zl,;!#X:C3!#?:,1!~=87O3S3n!}4&n!#Wy&3!#?f/!~@1!sX$!$6@%3pQ!w^'!#ZL'!~C8!s[$!$6=%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wy,3u!t=$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wy-!#ZW$!#INGNfM!~AOOKS3y!~>;GO!~>1w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|&'B!zr%B!|I+|!s,%}O2!s$K!y118!}g'<!s2&!#E^,!~@6fi!|n%i!~6-!}u%!}Y%!}D%!}'5!|jM!|7/!{c%!{7%!yx%!xe=!#894iQ3yO5O4Q!wI+!vEOO2O2Q!#5:9N!#5:,N!#5:8!#{o$f!#{n$S3~O2S4!xr$!#5C-17!|X$41Q3X!w_0R!#A9$4fI!#@W,!#i[1DO2Q3>O2S4!xA0!y9-!#?r'!#@y$!wD<!#XC$!}o$;!}G,<!#@>G!#A>/!#5#08O3S4!#fS$Q43!#@>C!sU$4!vv%44Q3tO!#@>53s!sv%3s!#4h3M!#4h:9O3S45!#4h%KO2S46!#@39J!#4e?IO2O2S47!#4e/N!#4e$48!#4e<K!#W2VO!#4dPO!#th+!#6V-48!#4M<K!#?eJKO3S49!#4J149O!#?e&]O2!s$O!#KX,EfOO1O2S4:!s8$!s5$Q46O2S4;!y?18!sP%!#4U%OO!#W214:Q4!#J%0!#4]%k!|U%k!}Y7N!|7%N!}Y%4<O2S4=!st$0!tK/!yI%>Q3g!t/0R!#L6$4fJ!}Y-!#cg%!#3<&!#sh'!#?G$4!}7$3!#ft$!}I:!#W4$!zM%<!y},=!}CG!#Ka$1!}C8!{k$!#d[$Q4@!}CD!sU$A!uW$Q4A!wZ$O!}C44!#Wb$Q45!}C4N!}C;:!#JJ'LO2S4B!}@:K!}@@!$P9%!}=-O!}=&C!}==L!#JMVk!}R7P!}TQ!#JM/!#3E-4C!}T=L!}TKLO3S4D!}T3DO!}T&4!}HF!s$3Q!}F+PO1Q4B!#J;/!#;L+Q!#;L,Q!#;L'S4E!y;,2bfP!|t%P!#@@&4F!sE0!$6:$f!$69$S4GO2S4H!y|/fMO2S4IQ!#<1$J!sA-R!#Jg$4fL!#Ic&4KQ13Q!#V%$!#b,'3NQ!#~J$!};&LQ13Q!#;z$!#@&%!}G4!#UR$!zH%>!y{,!$FsCS4MQ!#<E'1!}>8;O3S4!#4$$Q4N!#I\&4!#W2/!}A1!sX$P!}A&P!|K&!v3$Q!sb%R!sb'!se+q!se3S!t?&S!}_4P!}_;<O3S4T!t=&NO2S4U!#If,4!#[x$!#<j,!}e>L!tv%W!}h0Q!}h&X!}h=N!#If,4!#[h$!#<&GRfQ!}ZOOKS4!#{N;KO!#3q/4X!}i=!t}$S4[!}lGNO3S4\!}l3\!}l'2c!vQ%!#<IK!xn18!}R'<!s2&!#h'7E!}x-!s2$Q!yh%!sL-!#<4%m!|v%m!#<4,!}}%!}a%!}L%!}35!|yM!|F/!{r%!{<%!y}%!xj=!#7W4mQ4ZO5O4Q!wN+4!#@-R!#4o1!#k9$fQ!#4P%^O2S4_Q!uy+!vn'!|2%`Q4<!v`0R!#J$$4fM!#>e-!uG$!#o]$!sf+!$4B+!#I-'!#?/$!v_;!s`+!#{J+!#b\1?!|},@!#?#G!#{d/!#4g0!~n$!#aS%4a!#?#C!sU$b!yt%4bQ4UO!#?#6!$Ed%4T!#4F3Q!#4F:=O3S4c!#4F%OO2S4d!#?&9N!#4C?MO!|p$e!#4C/R!#4C%f!#4C<O!#IDV!#4BQ!#ID,!#64-4f!#4'<O!#>nJOO3S4g!#4$2gO!#ID&<O2!s$M!#yI0Q1KfS!#IG$h!s=$!s5$!#nE$!y?08!sM%!#4N%S!#4N;S!#4N,SO1Q4dO!#4N7o!sL$fo!#I\6R!t6$fR!}u&iO2S4jQ13Q4!$-~/!ya%kQ4G!t/0R!#JD$4fN!}u/!#X9$!#nP&3\Q!$-f$!#?G%!$26$!$2`,!}w6!#a},@!z=,A!#SyG!#zm/!}[1!|'$m!|c&m!}[D!sU$n!w%%4n!v}2!}[+c!sv&c!}[4!$Jb:f>!#I\'PO!#m$:!$IE?fN!t8%!}R-S!}R&o!}R=P!#IYVo!}g7T!}iQ!#IY0!#3Z,4o!}i=P!}iKPO3S4p!}i3pO!}i'MO2!s$SQ!}X+T!}X'!#IY'2bf!#7>$fT!#I''!$CH,2bf!#D}$fS!|b&rO2S4!$Bj,17fQO2S4tQ!#;t$u!sA-R!#J/$4fP!#I''vQ1!#Sz&!#lV'3iQ!#xO$!|b&wQ!#;w'!$8S-!|n/!#Sd$!yr%B!yM,C!#I'DxQ!#<B3!|e1?O3S4!$CM%4!$CM&S4z!sX1o!sX3{!|h&{!{r&!v3$!#f/$4}!sb'!se+q!se3~!t?&~!}-4T!}-;@O3S50!t=&RO2S51!#I',5!}71Q!}7@!}o$S53!}:0U!}:%54!}:=R!#I',55!t?$!#;iGVfU!}+OOKS56!#I':OO!#3C/54!};=!t}$S57!}>GRO3S58!}>258!}>+Y!vQ%9O!}7FO!#;Y3U!#;Y,U!#;Y;U!#;Y,UO1Q!yf%!sL-!#;Y%q!|t%q!#I%-!}{$!}_%!}J%!}15!|wM!|D/!{p%!{:%!y{%!xh=!#7#4qQ56O5O4Q!wL+!vaK!s$'!uQ'!$Pv0!{f$:Q4i!v>0R!#IG$4fQ!#=h,!#a-$!#ka'41Q!$,w$!#j`+!#LE$!v6:13Q!$EX'!#HQ1C!|K,D!#HQG|Q1!#45:!~<$!$E&$Q5;!#=tC!sU$<!yD%5<Q51O!#=t55!%&_$Q50!#3l3U!#3l:AO3S5=!#3l%SO2S5>!#=z9R!#3i?!#Wf$5?!#3i/V!#3i%@!#3i<S!#HQVW!#3hP!#HQ,!#5Z-5@!#3Q<S!#=fJSO3S5A!#3N2AO!#3N&hO2!s$K!#HO%2bfVO2S5BQ1<fV!#=,$5C!y118fW!#3h,W!#3h;W!#3h,WO1Q5>O!#3h7s!sL$fs!#HC05BQ5CO2S5D!sX,2bf!$kg$fU!ti&EO2S5!#SE0!y^$GQ4r!t:0R!#I6$4fR!}d/!#Vt$!#kl&4>Q!$+]$!#>j$5!sD$!#Si%!}m:!#W@$!zb%D!z:,E!}XH!$+t/!}X1!|$$!%CU%5I!}XD!sU$!#m]$Q5J!w02!}X+!$EG$Q5=!}X4V!}X;B!#HN'TO!#HN:S!}R@R!t8%!}O-W!}O&K!}O=T!#HNVs!}d7X!}fQ!#HN/!#3W-5K!}f=T!}fKTO3S5L!}f3LO!}f'fO2!s$SQ!}a%W!{v&M!#HL/WO2Q5MO2S5N!xx/fUO2S5OQ!|L%P!sA-R!#I#$4fT!#G{&5QQ1!#RA&!#jn'4IQ!$#y$!|7&RQ1!$'D1!|C44!#Q_,F!xz,G!#G{C5SQ!#;e-!|:6CO3S5!#[G%5!#[G&S5U!sX1o!sX3V!|=&V!{G&!v3$W!sb%X!sb'!se+q!se3!$uh%5!$uh3fX!|[;DO3S5Z!t=&VO2S5[!#G{-\!t=$!#;{,!|d>!}D$S5]!|g0Y!|g&^!|g=V!#G{-!#W^$!#;;GZfY!|YOOKS5`!#G{:SO!~p05^!|h=!t}$S5a!|kGVO3S5b!|k3b!|k'4=!vQ%cO!|dG!xj08fY!#;7,Y!#;7;Y!#;7,YO1Q5!$KZ9u!|r%u!#\T6X!t6$fX!#S7&5dQ13Q!}v%!}a%!}H5!}6M!|[/!|/%!{Q%!z:%!y#=!#6k4uQ5`!#H:$!wc'!vxI!s$,Q!#4C1!{w$eQ5C!vQ0R!#>0$4fU!#=N-!#_^$!#>6&4`Q!$&]$!#GY'!$58-!v05!tA+!$[F+!#H;1!|c-H!#_1G!$gp/!#4M0!~T$f!yU%5f!#=aC!sU$!$Ql$Q5gQ5[O!#=a6!%W}%5Z!#4+3Y!#4+:EO3S5h!#4+%WO2S5i!#=g9V!#4%?UO!zV$j!#4%/Z!#4%%k!#4%<W!#H;V[!#4$P!#H;-!#5r,5k!#3i<W!#=SJWO3S5l!#3f2lO!#3f&HO2!s$I!#H9+YO2S5mQ1<fY!#=V%!$He18f[!#4$,[!#4$;[!#4$,[O1Q5iO!#4$7!$ym$fw!#4$6!yi%fZ!tX&oO2S5!$U[&5mQ5nO2S5!#Rw0!y\$rQ5M!t:0Rf!#<I$fV!}i/!#V+$!#jI&4kQ!$'3$!#?$%!sD%!$5K,!}r5!#VP$!z`%H!z8,I!#H9G!$fQ/!}V1!{~$t!|^&t!}VD!sU$!#7h$Q5u!w02!}V+h!sv&h!}V4Z!}V;F!#H9'XO!#H9:W!}P@!w3&!}M-[!}M&v!}M=X!#H9Vw!}b7\!}dQ!#H90!#3U,5v!}d=X!}dKXO3S5w!}d3!{f$!}d$FO2!s$S!{l$o!$WE-!}w%x!|&&y!xq-R!#=_$4fX!#Go'zQ13Q!#Qb$!#iZ'4tQ!#~P$!{m&{Q1!$%H1!{y4!#QL$!x}%J!xX,K!#GoD!#s7$!#;H/!{p1GO3S5}!zx&}!#Go'~Q!{s<GO3S6!zc$4Q6!#gU&YO2S61!sb$6!|$4!{Y0!se$!$Hg%63!|94\!|9;HO3S64!t=&ZO2S65!#Go,66Q!|B/Y!|B@!|z$S6!$Gr0]!|E%6!$Gr=Z!#Go,69Q1!#:oJ^f]!|7OOKS6:!#Go:!#E5%!u/'6!$H2=!t}$S6;!|IGZO3S6<!|I26<!|I+j!vQ%=O!|@E!xh08f]!#:k,]!#:k;]!#:k,]O1Q61O!#:k7y!|p%y!#:k6\!t6$f\!#:k$6>O2S6!%&o0[!sH%[!sH&@O2S6AQ13Q!}~%!}e5!}SM!|x/!|L%!{n%!zW%!yD=!#6f4yQ6:O5O4Q!x$+!w=G!s$/Q!#4E1Y!vS%Y!#=1,!#_H$!#ij'5:Q!$$u$!#Gt+!$3l,!up5!x%'!$d|,!#Gt1K!|h,L!#=DG!$q;,!#4R2!~Y$!$VX$Q6B!#=DC!sU$!%1,$Q6CQ65O!#=D56!%-T$Q64!#413]!#41:IO3S6D!#41%[O2S6E!#=J9Z!#4-?!#rI$6F!#4-/^!#4-%G!#4-<[!#GtV_!#4,P!#Gt,!#5w-6G!#3n<[!#=6J[O3S6H!#3k2HO!#3k&sO!{CF!$Tr,!wJ%IQ6!$9018f_!#3{,_!#3{;_!#3{,_O1Q6EO!#3{7!#|y$f{!#3{6^!t6$f^!#Tj&6J!sE0]!sE%]!#3x%KO2S6!%-h&!u0$!t>0R!#H_$4fZ!}a/!#U^$!#RW&5GQ!$%t$!#>}$6!#U@$!$3[,!}j5!#V&$!zX%L!z0,M!}NH!$oc/!}N1!{v$!$Jm%6N!}ND!sU$O!w8%6O!w42!}N+D!sv&D!}N4^!}N;J!#Gl'\O!#Gl:[!}H@Z!t8%!}E-_!}E&P!}E=\!#GlV{!}Z7`!}\Q!#Gl/!#3M-6P!}\=\!}\K\O3S6Q!}\3QO!}\'qO2!s$S!{Q$>!#Gl,R!#=C$4f\!#GQ&6!zb$!#Pz$!#[k'5OQ!#rV$!{R&SQ1!$#p1!{^4!#Pd$!xb%N!x=,O!#GQC6TQ!#:}3!{U1KO3S6!%`{%6U!#GQ&6VQ!{X<!sX$W!{X&!$B&$Af]O2S6!#EY%!#;;'!se+q!se3!#[<%6!#[<4`!{v;LO3S6[!t=&^O2S6\!#GQ-!#t1$!#;4,!|#>!|_$S6^!|&0a!|&&_!|&=^!#GQ-`Q1!#:LJbfa!{tOOKS6a!#GQ:!#?x%!|'+_!|'=!t}$S6b!|-G^O3S6!%%G26!%%G'5!#8V%dO!{{C!xf08fa!#:R,a!#:R;a!#:R,aO1Q!y`%!sL-!#:R%}!|n%}!#:R6`!t6$f`!#:3%eO2S6!%%<0_O2S6gQ1<f_!sK&hO2S6!%\1,17!{/%jQ6K!t,%!}x5!}fM!}3/!|_%!|%%!zj%!yW=!#6^4}Q6a!#Gd$!x;'!wPE!s$1!u?'p!s+$d!tI$3Q5eQ!$%T$!#Ff'!#JF%!uT:!vD+!$ba+!#GH1O!|_,P!#<xF!#=b$1!#4I7!~P$!&;&%6k!#<xC!sU$l!y^%6lQ6\O!#<x6!#MD$Q6[!#4$3a!#4$:MO3S6m!#4$%!y[$n!#<~9^!#3}?]O!|R$o!#3}/b!#3}%p!#3}<_!#GHVc!#3|P!#GH-!#5n,6p!#3e<_!#<jJ_O3S6q!#3b2qO!#3b&NO!{#G!#GF%R!#8J$rQ14f^Q1VO2S6!$GO/Q18fc!#3|,c!#3|;c!#3|,cO1Q6!yw3!#3|$p+01@!sO$!s0$!#4&6!&E4$fb!#3]%!x?$u!sH0aO2S6vQ1<fa!sK&wO2S6x!tb/!yr%yQ6h!t,+6rQ6s!s4%!#U&%!#R;'rQ!$%d$!#?+%!#U<$DQ!}z>!#UN$!zh%P!z@,Q!}^H!$mX/!}^1!|-${!|f&{!}^D!sU$|!w@%6|!w<2!}^+!$Sy%6m!}^4b!}^;N!#GX'`O!#GX:_!}X@^!t8%!}U-c!}U&}!}U=`!#GXU!y`%!}m6d!}oQ!#G[0!#3`,6}!}o=`!}oK`O3S6~!}o3~O!}o'!#9zQO2O2Q!}p%_!}p$Q2^Q!#PG$6!%`t&5xQ!#sK$!{=%7!tp$!#~y/!{I4!#P;$!xM%R!x$,S!#GCC71Q!#:x3!{@1OO3S7!y%$<Q72!#GC&7!zi1!{C0!sX$!%0A%7!#fW&aO2S7!%jG$76Q!{P2!{%0!se$7!t?&7!{a4d!{a;PO3S7!&E=%fbO2S79!#GC,7:Q!{j/a!{j@!%q<$7;!{m0e!{m%7<!{m=b!#GC,7!#=l$!#:GGffe!{\OOKS7>!#GC:_O!}v07<!{k=!t}$S7?!{nGbO3S7@!{n27@!{n+p!vQ%AO!{aA!xd08fe!#:C,e!#:C;e!#:C,eO1Q75O!#:C:!%{c$!s0$!#:C6d!t<$fd!#Zs&7B!sE0!$br$fc!#:=$7CO2S7!$EH,17!{,%EQ6w!tN0R!#HH$4f`!#Z},!~4/!}zM!}G/!|s%!|=%!z~%!yk=!#6]7BQ7>O5O4Q!xR+!wgC!s$3!u<'!#k5,17!$#D,!#G[+!#J=$!uX:!s`+!$a9+!#G[1S!|w,T!#<{G!$h~=!~h$!$uO$Q7F!#<{C!sU$G!yx%7GQ79O!#<{57!&$K$Q78!#4@3e!#4@:QO3S7H!#4@%cO2S7I!#=%9b!#4=?aO!zj$J!#4=/f!#4=%!$G_=c!#G[Vg!#4<P!#G[,!#6--7!$GH=c!#<jJcO3S7!$GH27!$GH'6!{2FQ2^Q6gQ6!#cs18fg!#4$,g!#4$;g!#4$,gO1Q7IO!#4$:!%lp$!s0$!#4$6fO2S7MQ1<ff!#3d%NO2S7O!sK0e!ta$fe!sH&PO2S7Q!tb/!y\%RQ7!$;^2!${Z$fb!#4--iQ!#44'13Q6IQ!#ux$!#?<%SQ1!#Rj'!}r:!#U=$!z`%T!z8,!&@%G!$l$0!}V1!{~$!$Hr%7T!}VD!sU$!$>7$Q7U!wJ2!}V+!$=U$Q7H!}V4f!}V;R!#GS'dO!#GS:c!}P@b!t8%!}M-g!}M&V!}M=d!#GSYD!}e7h!}gQ!#GS/!#3X-7V!}g=d!}gKdO3S7W!}g3WO!}g'!%aIV6gQ6e!}}$!#];&6jQ!#q0$!{0&XQ!#:@'!#P/%!{<4!#P%$!x@%V!ws,W!#GFDYQ!#:c3!{31SO3S7!#fJ%7!#fJ&S7!$0h1o!sX3!#jE$Q7\!z@&eO2S7!#Xl$7^Q!{C2!zt0!se$!%k7%7_!{T4h!{T;TO3S7`!t=&fO2S7a!#GF-bQ!{]/e!{]@!%`a$7c!{`0i!{`&d!{`=f!#GF-!$Ts$!#:2Gjfi!{OOOKS7f!#GF:cO!}i07d!{^=!t}$S7g!{aGfO3S7h!{a3h!{a+J!vQ%iO!{R?!xb08fi!#:B,i!#:B;i!#:B,iO1Q!y\%!sL-!#:B+!%t6$!s0$!#:B6!$@6$fh!#GD'j!sE0g!sE%g!#:<%kO2S7!&Ce,17!{'%mQ7P!tN0R!#HE$4fd!#:<-xQ!#:B'!}xM!}E/!|q%!|;%!z|%!yi=!#6N7FQ7f!#GD$!xP'!weA!s$5Q!#jW1!#~r+!#F\'!#Gf-!uR5!s`+!$U@+!#G>1W!|o,X!#<fF!$j@-!#4Y2!~`$!%l:%7n!#<fC!sU$!%4s$Q7oQ7aO!#<f6!#n2$Q7`!#483i!#48:UO3S7p!#48%gO2S7q!#<l9f!#45?eO!zd$r!#45/j!#45%s!#45<g!#G>Vk!#44P!#G>-!#5~,7s!#3u<g!#<UJgO3S7t!#3r2tO!#3r&!{+DQ2^Q6vQ6w!xk18fk!#3x,k!#3x;k!#3x,kO1Q7qO!#3x:!%uO$!s0$!#3x6j!t<$fj!#3Y%uO2S7v!sH0iO2S7wQ1<fi!sK&xO2S7!$:f-7!yZ%zQ7k!tT0Rff!tL$ff!#3~,!#T~$!#hC'6yQ!#ub$!#?2%{!s;$JQ!}p>!#Tz$!z^%X!z6,Y!}TH!$]|/!}T1!{|$|!|\&|!}TD!sU$!#x[$Q7}!wJ2!}T+p!sv&p!}T4j!}T;V!#G<'hO!#G<:g!}N@f!t8%!}K-k!}K&!&O@=h!#G<YH!}c7l!}eQ!#G<0!#3V,7!&P/=h!}eKhO3S80!}e28!vq$!}e$!$rGV6vQ6t!$0F%7EQ!#pb$!{&%81Q13Q!#~6$!#Oj%!{647!#O@,Z!wm,[!#G6C8!xv$!#:[0!{,1WO3S8!$O,%8!$O,&S84Q!{0<!sX$5!{0%8!%ox&iO2S8!%`I$87Q!{=2!zn0!se$!#Z<%8!#Z<4l!{N;XO3S89!t=&jO2S8:!#G6,8!%lY$!#:j,!{W>!|7$S8<!{Z0m!{Z%8=!{Z=j!#G6,8>Q1!#:&Jnfm!{IOOKS8?!#G6:gO!}c08=!{X=!t}$S8@!{[GjO3S8!%,d28!%,d'6u!vQ%BO!{J=!x`08fm!#::,m!#::;m!#::,mO1Q8!#9k1!#::,!%%Y$!s0$!#::6lO2S8CQ1<fl!#9p$8!s'$!%Y}0!$&y$fk!sH&FO2S8G!tb/!{/%HQ7x!tT0R!#H;$4fh!#::-QQ!#:@'!}|M!}I/!|u%!|?%!{$%!ym=!#6L7JQ8?O5O4Q!xT+!wi?!s$7!u0'x!u6?!v<+!$TI+!#Fv1[!|W,\!#<HG!&?I=!~H$!%/f%8!%/fD!sU$!%/f%8JQ8!'0p78!'88%89!#3x3m!#3x:YO3S8K!#3x%kO2S8L!#<N9j!#3u?iO!|J$M!#3u/n!#3u%N!#3u<k!#FvVo!#3tP!#Fv,!#5f-8N!#3]<k!#<7JkO3S8O!#3Z2OO!#3Z%7DO!zXA2^Q7RQ!#r?$[O2S8P!xs18fo!#3j,o!#3j;o!#3j,oO1Q8LO!#3j:!%rj$!s0$!#3j6!#NK$fn!#Sx&8Q!sE0!$+/$fm!#3d%RO2S8S!t\/!y\%TQ8F!tN0R!#H#$4fj!#3d-lQ!#3j'13Q7RQ8PO2S8UQ13Q!$0y$!}k;!#TO$!zY%\!z1,]!}OG6!&b[,!}O3!{w$V!|W&V!}OD!sU$!$G\%8W!w=2!}O+!&BG$Q8K!}O4n!}O;Z!#Fq'lO!#Fq:k!}I@j!t8%!}F-o!}F&!%sP=l!#FqYL!}^7p!}`Q!#Fq/!#3Q-8!%sR=l!}`KlO3S8Y!}`3YO!}`'!#9JQO2O2!}q&d!}q&Z!~+$BQ!#O9+!{$47!$7R,^!w_,_!#FcD[Q!#:H3!zw1[O3S8!#:Z$Q8\!#Fc'!%Bb1o!sX3^!zz&!$>\$AfmO2S8_!sb%`Q!{/2!z`0!se$!%oN%8!&Q{4p!{@;\O3S8b!t=&nO2S8c!#Fc-!$FC$!#:W,!{I>!|%$S8!%nY0q!{L&!%nY=n!#Fc-gQ1!#9oJrfq!{;OOKS8h!#Fc:kO!}U08!%nq=!t}$S8i!{MGnO3S8j!{M3j!{M+O!vQ%!&iJ;!x^18fq!#9u,q!#9u;q!#9u,qO1Q!yX%!sL-!#9u+!%m=$!s0$!#9u6!#Ut$fp!#9V%lO2S8!'&p0oO2S8nQ1<fo!sK&!s8$!&rx0!{,$qQ8R!tT0Rf!$Jg$fl!#9{-yQ!#:%'13Q7mQ!#{6$!#Qq%r!s;$!~4F!}Y/!},%!|O%!{8%!y}=!#6N7NQ8h!#Fs$!xd'8!&nEQ!u&'!u0:!vH+!$Sg+!#Fm1_!|a,`!#<DG!&39-!#4K1!~R$!&E$%8s!#<DC!sU$t!yh%8tQ8cO!#<D6!'f{%8b!#4&3q!#4&:]O3S8u!#4&%!yM$v!#<J9n!#4#?mO!y2$w!#4#/r!#4#%x!#4#<o!#FmVs!#3~P!#Fm-!#5p,8x!#3g<o!#<3JoO3S8y!#3d2yO!#3d&lO!zP?2^Q7MQ7!#bO18fs!#3j,s!#3j;s!#3j,sO1Q8vO!#3j:!%pH$!s0$!#3j6rO2S8zQ1<fr!#3H%{O2S8|!sK0q!ta$fq!sH&}O2S8!%,@/!yV$90Q8o!tT0R!#Gh$4fn!#3j,!#T/$!#gI'7!tK$g!#3j&91!s;$OQ!#G3'!}l5!#Qy$!zZ%`!z2,a!}PH!#rq/!}P1]O3S9!tt$<Q92!}PD!sU$3!wN%93!wJ2!}P+!'8>%8u!}P4r!}P;^!#Fn'pO!#Fn:o!}J@!t8&!}G-s!}G%9!%q;=p!#FnYP!}_7t!}aQ!#Fn0!#3R,9!%q==p!}aKpO3S95!}a295O!}a'jO2!s$S!}t$k!}}$!#Nw$!zp4!#Nx$!wt%b!wO,c!#F^C9!%,Q$!#:9/!zg1_O3S9!$MZ%9!$MZ&S98Q!zj<!sX$9!zj&!#e+&qO2S9:!sb%!&RY'!se+q!se3!'3~$Q9<!{04t!{0;`O3S9!%lc&rO2S9!%lc,S9!$EM$!#:H,!{9>!$KH$9@!{<0u!{<&A!{<=r!#F^,9!$J-$!#9`Gvfu!{'OOKS9C!#F^:oO!}E09A!{:=!t}$S9D!{=GrO3S9E!{=3E!{=+v!vQ%!%A59!x\18fu!#9p,u!#9p;u!#9p,uO1Q9!'r28p+01!%kK$!s0$!#9p6!%HU$ft!#YS&9G!sE0!#AX$fs!#9j$9HO2S9I!t\/!z}%JQ8}!tN0R!#G]$4fp!#9j-!#ea$!t0'8HQ!#zP$!#9j%KQ13Q!$/u$!~+A!}Q/!|}%!|G%!{0%!yu=!#667RQ9CO5O4Q!x\+9!%F$Q!t|'!u&4!vB+dO2Q8Z!v?&!|t$c!|L,d!#;wG!&0W-!#461!~=$!%8Y$Q9L!#;wC!sU$!&Ep$Q9MQ9!%nx79!%nx%9!%nx4u!#3m:aO3S9!'f6%fsO2S9O!#;}9r!#3j?qO!x}$P!#3j/v!#3j%Q!#3j<s!#FIVw!#3iP!#FI,!#5[-9Q!#3R<s!#;fJsO3S9R!#3O2!}v$mO2Q8G!zA>2^Q7wQ7!#:L18fw!#3U,w!#3U;w!#3U,wO1Q9OO!#3U:!%nl$!s0$!#3U6v!t<$fv!#3U'S!sE0!#Be$fu!#3U%TO2S9!%mL/!yN%VQ9H!tN0Rfr!tF$fr!#3U-pQ!#3['13Q8TQ!#sk$!#3U%WQ13Q!$/O$!#SW%!#3a38!'V},d!z&,e!}HG7!$8R=!{p$!$9d$Q9X!}HD!sU$!%DU$Q9Y!wD2!}H+!%89%9N!}H4v!}H;b!#FA'tO!#FA:s!}B@r!t8%!}?-w!}?&Z!}?=t!#FAYT!}W7x!}YQ!#FA/!#3J-9Z!}Y=t!}YKtO3S9[!}Y3[O!}Y'EO2!s$S!}n$u!}w$!zj49!#My,f!wI,g!#F;D\Q!#9|3!za1cO3S9!%AV$Q9]!#F;'^!zd=!sX$_!zd&_!yn&uO2S9!$l8$9a!zq3!zJ0!se$!#Xo%9!#Xo4x!{&;dO3S9!&UK&vO2S9!&UK,S9e!{30u!{3@!{k$S9f!{60y!{6&g!{6=v!#F;-h!{9;!zy5zfy!z}OOKS9i!#F;:sO!}?09g!{4=!t}$S9j!{7GvO3S9k!{73k!{7+!&7N$9!#Y<7!xZ18fy!#9b,y!#9b;y!#9b,yO1Q!yT%!sL-!#9b+!%iK$!s0$!#9b6x!t<$fx!#9b'!#el0w!sE%w!#9b%nO2S9!'NP0!z{$pQ9T!tN0R!#G:$4ft!#9b-~Q!#9h'13Q8qQ!#yi$!#9b%!$,-$EQ!#YO+!~&:!}O/!|{%!|E%!{-%!ys=!#6-7VQ9i!#F9$!xZ'9!#^,?!s$5!tv'!t|-!v<+!$Q_+!#e]1g!|K,h!#;pG!&Mu=!~<$!'9I%9r!#;pC!sU$!&9t$Q9sQ9!&W\79!&W\%9!&W\4y!#3l:eO3S9t!#3l%wO2S9u!#;v9v!#3i?!$6p$9!':>0z!#3i%!':>=w!#F:V{!#3hP!#F:-!#5Z,9!'9~=w!#;_JwO3S9x!#3N2!}X$mO2Q8p!z@<2^Q8CQ8!#B+18f{!#3T,{!#3T;{!#3T,{O1Q9uO!#3T:!%m5$!s0$!#3T6!'c0$fz!#35%yO2S9z!sH0!s9${Q1<fy!sK&|O2S9}!tb/!yR%~Q9n!tT0R!#G?$4fv!#3Z,!#SO$!#fA'90Q!#sH$!#3Z$:!w8$!$-j$!#S?%!#3f3!#S9$!zV%h!z-,i!}LH!$\D/!}L1eO3S:!wE&:1!}LD!sU$!sH$4Q:2!wJ2!}L+!%x?%9t!}L4z!}L;f!#F>'xO!#F>:w!}F@!#g4%!}C-{!}C%:3!}C=x!#F>YX!}[7|!}]Q!#F>0!#3N,:3!}]=x!}]KxO3S:4!}]2:4O!}]'mO2!s$S!}t$R!}}$!zd-!#N<$!wh%j!wC,k!#F8C:5Q!#:%3!z[1gO3S:!'p6$Q:6!#F8&:7!z^=!sX$!+RB%:!%4'&yO2S:9!sb%:!zk3!zD0!se$!&T&%:;!z|4|!z|;hO3S:!$=5$AfzO2S:=!#F8,:>!{,0y!{,@!{e$S:!&S50}!{0&!&S5=z!#F8,:A!{3;!zs5~f}!zwOOKS:B!#F8:wO!}90:!&SM=!t}$S:C!{1GzO3S:!'4k2:!'4k'8!&eC$:!#NP5!xX18f}!#9`,}!#9`;}!#9`,}O1Q:9O!#9`:!%gm$!s0$!#9`6!$\m$f|!#F6&:F!sE0!%Ew$f{!#9Z$:GO2S:!'5,0!zy$IQ9|!tN0R!#G7$4fx!#9Z-!#d_$!#f1&9JQ!#y8$!#9Z%JQ13Q!$-L$!#YD%!#9f3!~$%!}M/!|y%!|C%!{+%!yq=!#5~7ZQ:BO5O4Q!xX+:!#S?Q!tp'!$C-0l!vX%l!#F03k!|C,l!#;bG!+2'1h!~43!$A5%:K!#;bC!sU$!+sZ%:LQ:=O!#;b5:!#r3%:!#r34}!#3d:iO3S:!$?9$Af{O2S:N!#;h9z!#3a?yO!xx$O!#3a/~!#3a%!%kF={!#F0Up+01@!#3cP!#F3,!#5U-:!%k2={!#;TJ{O3S:!%k22:!%k2'9I!z;:2^Q8nQ8!'_E18!uT$!#3R+!s5&!#3U8!sR-4!s5,Q:NO!#3[:!%$Z$!s0$!#3[6!&s8$f~!#3['R!sE0!&3&$f}!#3[%SO2S:T!tb/!yY%UQ:!'%;2z!tF$fz!#3[-!up$!#f7'9VQ!#s%$!#3[%VQ13Q!$-:$!#S=%!#3g3!#S7$!z]%l!z5,m!}SG!$[A0!}S1!{{$!+M3%:!+M3C!sU%!+M2%:X!wD2!}S+!+Vw%:M!}S4~!}S;j!#F7'|O!#F7:{!}M@z!t8%!}J,!y9$!}M&Y!}M=|!#F:Y\!}e:A!}jT!#F@/!#3^-:Y!}j=|!}jK|O3S:Z!}j3ZO!}j'!#p3=!s$;!~'$l!~4$!zg$!#N8$!wk%n!z[,o!#F:D[Q!#:33!z^1kO3S:!$LA%:!$LA':!$LA=!sX$!$LA%:!$LA&}O2S:!$LA$:!$LA@!se$!$LA%:!$LA3!xO$!{&;lO3S:!$LD&~O2S:!$LD-:!$LD0}!{3@!#Bj%e!{63B!{6&!$LG=~!#F@-!$LGLp+01C!t1$!{'UOKS:!$LS;!+:E%!{:+!$LS=!u1$S:!$LSG~O3S:!$LS2:!$LS'9S!v`%!$GX3!xh18!uh$!#9y0B!#9y>B!#9y0BO1Q:!$LW<!zE%!s0$!#9y5!w/$!tH$!ym&!#:#%l!sK3@!sK+!+Aq$S:mO2S:!&SO/!{I%oQ:!+h?0R!#Gc$4f|!#:,-}Q!#:3'13Q9p!#yY%[O2S:pO2S:q!s>$GQ!#Yk+!#:<3!~S%!}x/!}L%!|n%!{T%:!$L`P^Q:!$L`$!xq+:!$L`R8!++Z0!$PY+!#F_1o!#4U+p!#<2G!#rx=!~V$!#ei%:!#eiD!sU$!#ei%:sQ:!$LH7:!#rW%:b!#416B!#41:mO3S:!#el%!yP&S:!#eo:~!#41?}O!zK$v!#412C!#41%!#er<!tG&!#FkWDp!#46[!#Fw-!#67,:!#f+<!tw7!#3w:!sR%3S:!#f22:!#f2'9o!zQ82^Q8zQ8{!y$18!ud$!#4$0D!#4$>D!#4$0DO1Q:!#f:<!%`H$!s0$!#4$9!+K?$!x@&!#4$%y!sK3B!sK+!'{L$S:zO2S:!uB0!vd&S:|Q:m!t]0R!#H3$4f~!#4',!#TI$!#g''9~!#sz%!#G2%!#4I$SQ!#T9+!#443!#T3$!{&%p!}~,q!}~H!$w7=!|K$!'>G%:~!}~DmO3S;!|b$4Q;0!wS2!}~+!#fC%:t!}~7C!}~;n!#G5&!{k$O!#G89!w@$!}{@~!tA%!}x1D!}x%;1!}x@A!#G>Y`!~8:!zt%p!~=Z!#GJ0!#4C,;1!~=@A!~=NAO3S;!,9n2;!v_$!~=$!#fjWzQ9HQ2^Q!#OK$!zs%r!zs,s!#GJC;!zv%~!zv=oO3S;!&OF%;!&OF&S;5!zy=!sX$6!zy&6!z$,BO2S;7!se%8!{13!z_0!sh$!%#S%;9!{B7E!{B;pO3S;:!tC,CO2S;;!#GP,;<!{K3B!{K?!xU'2S;=!{Q3F!{Q&>!{Q@C!#GY,;?!{T;!{<8G!t4$p!{F`OKS;@!#Ge9p!#:A%!}{-;>!{X@!uC$S;A!{[JCO3S;B!{[3B!{[+z!vx%C!{>2!y/08!u{$!#:j0F!#:j>F!#:j0FO1Q!z5%!sR-!#:j+!%g+$!s0$!#:j9!+Rx$!s0$!#:j&;D!sK3D!sK+!+cB%;EO2S;!%^C/p!{k'GQ:z!t]0Rp!#H|&!tX$A!#:p-TQ!#:v'13Q:I!#{8%!#:p$;!#;6$mQ!#[N+!#:|3!~{%!~H/!}t%!};%!{v%!zW=!#7,7bQ;@O5O4Q!xx+!x23!s$C!#4a/s!#4a+t!#<VG!'H%=!~_$!%4g%;!%4gD!sU$!%4g%;JQ;;O!#<V5;!+w&$Q;:!#4:6!+rZ;qO3S;K!#4:+!y,$L!#<\<C!#47B!+r`$;M!#472!+rc%;N!#47?D!#G\YHp!#49g!#Gh,!#6I-;N!#3w?D!#<QMDO3S;!%5B2;!%5B':!'#G5Q2^Q9pQ:!#C?18!un$!#3z0H!#3z>H!#3z0HO1Q;!%58<d!~H+d!#3z9!+pA$!s0$!#3z'P!sK3F!sK+!,%5$S;QO2S;!#h9,!#3z$!sA$SQ;EO!#3z3C!tX+!+pb-!#US$!#h`':U!#uX%!#3z%!s>$!$0\$!#UC%!#4-3:!#gx,t!~<,u!~<G!$]$0!~<1!|a$!&V5%;U!~<D!sU$!'?N%;V!wY2!~<+!#sE%;K!~<7!+o?;r!#Gl-!,Hr;!wF$!~6CC!tD%!~31!+oB%;W!~3@E!#GoYd!~K:Ip!~Pk!#G{/!#4b-;W!~P@E!~PNEO3S;X!~P3XO!~P'!'$3V!#]G$v!{T$Q2^!{'&v!{',w!#G|DYQ1!#qH,!{-6sO3S;!%uX%;!%uX';!%uX=!sX$!%uX%;\!z8,FO2S;!%u[$;!%u[@!sh$!%u[%;_!{R7I!{R;tO3S;`!tC,GO2S;!%ua-;b!{[3F!{[C!|A$S;c!{^3J!{^&d!{^@G!#G|-!%umLp+01K!t4$p!{SlOKS;f!#H0=!#9&%!{e+d!{e@!uO$S;g!{hJGO3S;!%vB2;!%vB':R!w+%!%iU/!y918!v,$!#;20J!#;2>J!#;20JO1Q;!%v><!%gv$!s0$!#;29!#C3$!s0$!#;2'j!sK3H!sK+!+x{$S;kO2S;!$A+/p!{u'mQ;QO!#;23E!tX+E!#;2-{Q!#;8'13Q:o!#}/%!#;2%!#;P$FQ!#\J+!#;>3!#\D$!~R/!}~%!}E%!|$%;!%vePfQ;!%ve$!xv+;!%veR!t^&!#uT=!~3$o!~n&o!#<:C!sU$!+bB%;pQ;!%u17;!%u1%;`!#3f6!+mN;uO3S;q!#3f+HO2S;r!#<@<G!#3cBFO!x+$s!#3c2!+mc%;t!#3c?H!#GPYLp!#3es!#G\-!#6%,;t!#3K?H!#<2MHO3S;u!#3H2uO!#3H&n!yq42^Q!$Yq0!yn1!x;$!$mP$Q;v!#:z'w!yq=!sX$!$;5$Q;xQ;r!sX%y!yt4!%5J$Q;q!yt7K!yt;vO3S;z!yt,IO2S;!,A}-;|!yw3H!ywCG!tq%}!yw3L!yw&~!yw@I!#:\,<!yzQMp!z#wOKS<1!z$,!|F-;~!z$@!u@$S<2!z'JIO3S<3!z'2<3!z'+!%MG$<4!z+-!yL08!ut$!#:K0L!#:K>L!#:K0LO1!yu&!sR-!#:K+!%h/$!s0$!#:K9!#JJ$!s0$!#:K&<5!sK3J!sK+!,$i%<6O2S<!$LB/p!#5=%<8Q;!%|r1p!#Og&!tX$G!#:K,!#\>$!#p0':|!#}P+!#:N$<9!s>$RQ!#N~'!#:Z4;!'F?,x!#FU+y!#NZG!~V$!~&%!}V%!|J%<!#KDPhQ<1O5O4Q!yO+!xa/!s$G!#40?vO3S<!#ZR%<:!#:xC!sU$!,{,%<;Q;!,@J7;!,@J%;z!#4&6!+v';wO3S<<!#4&+JO2S<=!#:x<I!#4#B!+v1$<>!#4#2!+v4%<?!#4#?J!#:xYNp!#4%y!#:~-!#6K,<?!#3|?J!#:~MJO3S<!&_+2<!&_+':{!yo22^Q9{Q9!#bA18p+01N!#4#0N!#4#>N!#4#0NO1Q<=O!#4#:j!~M+j!#4#9!$@E$!s0$!#4#'A!sK3L!sK+!,&1$S<BO2S<!'~~/!v^&S<DQ<!+H^0Rp!#H\&!tX$!+sx-!#\C$!#iE';G!#}O+!#4#%EQ13Q!$2|$!#\,%!#433!#\#$!#4#$z!#4#+{!#4#G!$en/!~M1!|r$!&\j%<!&\jD!sU$!&\j%<G!w\2!sX'<!$O&%<<!~M7!+sh;x!#[[-KO!#[[=J!~GC!&Sy%!~D1!+sk%<H!~D@K!#[[Yj!~\:Op!~a}!#[m/!#5,-<H!~a@K!~aNKO3S<I!~a3!{P$!~a$yO2!s$SQ9{Q9yQ!,5A/!zR/yO3S<!#>F$Q<J!#G'&<K!zU=!sX$!$VY%<L!y\,LO2S<!+WJ$<N!ze3!z;0!sh$!,yy%<O!zv7O!zv;zO3S<P!tC,MO2S<Q!#GI,<R!{#3L!{#C!{e$S<S!{&3P!{&&T!{&@M!#GI-U!{,;!zm8Q!t4$p!zw~OKS<V!#[9=!+tE1<T!{1@!ua$S<W!{4JMO3S<!#c{2<!#c{';!#8k%Y!zi+!yG08p+01P!#:g0P!#:g>P!#:g0PO1Q!zM%!sR-!#:g+!%i6$!s0$!#:g9!z_%!s0$!#:g'Z!sK3N!sK+!+}'%<[O2S<\!tn/p!|'']Q<BO!#:g3K!tX+K!#:g-lQ!#:m'13Q;S!#}L+!#:g%!~0$!$9c$!#[b%!#:s3!#[\$!#:g$|!#:g+}!#:gF!#HX$!~g%!~-%!|i%!{J=!#7Q7lQ<V!#Gh$!yM'!x_,!s$IQ!#4;>!~n$!%8+%<_Q<!+l}/!#;j'!'<=$Q<P!#3r6!+sV;{O3S<!#gs,NO2S<a!#;p<M!#3oB!+s\$<b!#3o2!+s_%<c!#3o?N!#G9Y!y{$!#3q~f{fz!#GE,!#6G-<c!#3W?N!#;bMNO3S<d!#3T2dO!#3T&R!yJ0!,1$+h!x@3eO2S<f!x~$e!x~$S<g!yw18p+01R!#4%0R!#4%>R!#4%0RO1Q<aO!#4%:n!~O+n!#4%9!+qw$!s0$!#4%'h!sK3P!sK+!,$8$S<iO2S<!&{B/!w'&S<kQ<[O!#4%3M!tX+!+rJ-!#UV$!#i%';m!#}S+!#4%%!#4J$DQ!#U@+!#453!#U7$!#4%$~!{T0!+r6G!#}j'<fQ<gO!#GL=!xB$m!wE%<m!w>2!~`+!#fm%<!#fm7!+qp;|!#GL-OO!#GL=N!~ZC!#:$%!~W1!+qs%<n!~W@O!#GLYn!~o:!~t~!~t0!#GX0!#5L,<n!~t@O!~tNOO3S<o!~t3oO!~t'PO2!s$SQ!~{%!#3?/!xw$n!#3^%!zE8}O3S<!#n4%<p!yL,PO2S<!%[a$<r!zU3!z'0!sh$!%}q%<s!zf7S!zf;~O3S<!$WW,QO!zi-S<u!zl3P!zlC!&-[$<!$W]3T!zo&!$W]@Q!#G9-!,QlLp+01U!t4$p!zd~!zd/OKS<y!#GE=!+r11<!$XS@!um$S<z!zyJQO3S<!,R_2<!,R_';!'|+$<|!zT&!yN08p+01T!#:@0T!#:@>T!#:@0TO1Q<!&ep;2!$T>$!s0$!#:@9!+p^$!s0$!#:@'}!sK3R!sK+!+zj%<~O2S=0!tn/p!|2&=1Q<!+c}1p!#HS&4!s0$!#:@-CQ!#:F'13Q<8!#|a+!#:@$=!sM$!$9@$!#[Y%!#:L3!#[P$!{z+A!{O0B!#:CG!,]r=}O3S=!&^%%=!,Oq-!~d%!}J%<!,U2L!wS%<!,U5$!yz+!y4'!s$KQ!#424<!$YR%<!$YR7!+qn:p+!$`W$=4!#3|+RO2S=5!#;j<Q!#3|B!+qw$=6!#3|2!+qz%=7!#3|?R!#GFYVp!#3~~!#3~5!#GR-!#6`,=7!#3d?R!#;\MRO3S=!+rU2=!+rU'<7!y$-!#GP+o!xM69O2S=:Q14Q=9Q=5O2S=!,Q^2p+01V!#490V!#49>V!#490VO1!t#$O!#4982!~_'22!#499!$A\$!s0$!#49&=<!sK3TO2S==!sN&!+~c$S=>O2S=!'ET/!w/&S=@Q<~O!#4<3Q!t['1!+qA-!#UD$!#i3'<D!#vR+!#4<%AQ13Q!$2J$!#U-%!#4H3<!,HO+p!$E|$!{g-!+q>G!$gv0!#4</!x=+!+/6%=!+/61=:Q=!,VK,!si'=!$^M%=4!~y7U!~y>A!#G_-SO2S=C!~v=R!~vC!#U'%!~s1!+q+%=D!~s@S!#GbX22!#339Wp!#38~!#388!#Gn/!#5t-=D!#38?S!#38MSO3S=!&+<2=!&+<'<5O2!s$SQ!#3>$!#3]2AO3Q=C!#Gq+!zn+!yY2BO3S=!#p;%=F!z?7W!z?>C!z?/UO!#G5-=G!z?3T!z?C!%%=$=H!zB3X!zB&I!zB@U!#G5,=J!zE;!z,8Y!t4$p!z7~!z75OKS=K!#G;=!+pv1=I!zC@!us$S=L!zFJUO3S=M!zF3M!zF+!$hq$=!%?V2!#9~&X!#9~0X!#9~>X!#9~0!sR$!yH'TO2S=!&#4;2!'b_$!s0$!#:39WO2S=P!#8W%!+pB%=QO2S=R!sQ3!&cj$!s0$!sN&SO2S=!%@u/!tb+UQ=!-Ib1p!#H\&4!s0$!#:6-jQ!#:<'13Q<]!#|a+!#:6%V!s>$5Q!#Gs'!#:B4!#[2$!|9+E!{f0F!#:6F;!'F_<p!~F'!%A2%=!%A2C!sX+!%A5%=XQ!wn,!~8%!|q=!#8874Q=!#6^$!zb+=!'v/G!s$,Q!#3X4U!#3XB!+pe$=Y!#3X2!+ph%=Z!#3X?V!#FiYZp!#3Z~!#3Z8!#Fl,!#6?-=Z!#3=?V!#:ZMVO3S=!&$l2=!&$l'<\!wo+!#Z\/!#9$1DO3S=!%@r%=!%@r'=]!xF0Y!#9i=E!#9i-WO!#9i'S=!#;/18p+01Z!#4X0Z!#4X>Z!#4X0Z!#4X-VO2S=!%;B;26!~x'26!#4X9YO2S=`!~y&!+gD%=aO2S=b!sQ3XO2S=c!sQ&!+s?$S=dO2S=!+{{/!te+fQ=S!#4[4U!#4['!+px-!#Ul$!#i4'<k!#vU+!#4[%g!s>$AQ!#H:'!#4g4!#UM$!wt+!|i1!+pnG!$g{0!#4[3!y;$!+eI%=h!#4[F!sX$!-+q$Q=iQ!wq0=]Q=^!s4&!y{-V!#3CB!,\H%!uU1!+p#%=j!#3@?W!#G6Y6!#3X9[p!#3]~!#3]8!#G60!#6A,=j!#3Z?W!#3ZMWO3S=!&,72=!&,7'<ZO2!s$SQ!#3R1Z!#3R=FO3S=l!~D,!}0$m!#3X&Q2^!sp0X!yGC!,,C$=n!yJ3\!yJ&o!yJ@Y!#F>-p!yM;!y58]!t4$p!y?~!y?5OKS=q!#F>=!#3y%!yK+o!yK@!us$S=r!yNJYO3S=s!yN3s!yN+!'=d$=t!#3<28p+01\!#8b0\!#8b>\!#8b0\O1Q=mO!#8U:!%sL$!s0$!#8U9[O2S=u!#6s%!+c2%=vO2S=w!sQ3ZO2S=x!sQ&!+wl%=yO2S=!,Uu/p!zv'{Q=!-]%1p!zR%!#8U%W!#8U-?Q!#8['13Q=1!#{%+!#8U%!$NE$ZQ!#FY'!#8a4=!-7E+p!$Cf$!{Z-J!#8UG!&#L<p!}U'!+n~%=}!#8UF!sX$!%Bf$Q=~!wq2!s['=!%lx$Q=l!#RM6[!#36=G!#?b-YO!#zG1!}k=!#8:78Q=q!#G8$!{\'=tO2!s$OQ!#3,Q^p!#32~!#328!#En-!#5o3!+qN$!~w@Z!#9DMZO3S>0!~t2>!wd$mO2Q=0!vU&!#eb+!xN2HO3S>1O2S>!y7$>!&-[$S>!yV1!#3=$^!#3L0^!#3L>^!#3L0^!#E0-ZO2S>4O!#3Y::!}v'2:!#3Y9]O2S>5!}w&!+bk%>6O2S>7!sQ3!#HF$!s0$!sN&8O2S>9!u%/!tb+:Q=yO!#3V3Y!t^'1!+n1-!#SM$!#fc'=@!#t?+!#3V$>;Q13Q!$0+$!#S7%!#3b3=!%7%+p!$<U$!yA-!+n#G!$^Q0!#3V3!xM$!$NG%><!#3VF!sX$!/U1%>=Q!wn13Q>2Q>3O!#3F0]!#3F=IO3S>>!xj,!v:$!#3I-!#@G1!#?U@YO!#<P/!vF%!+n%%>!$ZV@[!#EvY:!#3`9_p!#3e~!#3e8!#Ev/!v<5X!v<1>!$[H@[!#3mM[O3S>!$[H2>!$[H'<!-O2QO2O2Q!#3w%>!$-}+!#7{Jap+01`p!wK~!wK5OKS>A!wB>!+k93p!%Z:$!zX$B!wO@]O2O3S>!&+%%S>D!wUD]O3S>!#jr2>!#jr'=<O2O2S>!#^]18!ta$!#7j0`!#7j>`!#7j0`!#7j-\O2S>GO!#7j:!,dY$!s0$!#7j9!%/m$!s0$!tP4!sH%^O2S>H!sK&!+t@$S>IO2S>!'3M/!t\+KQ>8O!#7d3[!tX'1[!#7d-eQ!#7j'13Q=U!#wg+!#7d%LQ13Q!$,P$!#V@%!#7p3!#V7$!#4l'M!xj0N!#7dG!,b61!#7d1JO3S>!%|\%>M!#7dF!sX$!/Ta%>NQ!wh1!s[+q!s[6!$XD%>!$XD7_!#80=K!#DP-]O!#8,=\!#8,B[!|S1>B!#7x?]!#7xY<Q>AO5O4Q!}%'Q>!&tOR!}ZF^O3S>P!}Z3PO!}Z'T!so$2^!slA_O3S>QO3S>R!so1!&0c'=RO2S>!%,{1!~:$b!~I1b!~I?b!~I1b!~I/!}>$TO!~I;>O!~I'>!~I:!%|]$!s0$!~I:`O2S>!}:'!+l7%>VO2S>W!t{/!t\&Q>IO!~F4]!tU'1]!~F/zQ!~L+13Q=f!#ow+[O2S>XO2S>Y!sA$<Q!#CV'!~U5!#P'$!{0+O!~I0!+ifG!$Yp0!~I4LO3S>!%?u%>Z!~IG!sX$!#54$Q>[Q!wh1!~I;!s[$!#hZ%>\!~I7a!~I>M!~I/_O!~I>^!~IC!%:M%!#;v0!+j1%>]!~V@_!~VZ>!#?59c!tI$p!#??~!#??3!#CPA\!v<1>]!#?#?!v/2>RQ>SO2!s$QQ!#3g1!#4;6`O!%,='=e!#4k%!sV?aO3S>^!sY&S>_Q!#lg-!#4U'd!#4U0d!#4U>d!#4U0d!#4U-`O2S>!&ir;2!+l7'2@!#4U9!&cl$!s0$!#4U9b!sH+!+l_%>a!tu1!tV&Q>!/1/0R!wl&!#4O%_!#4O,!#Q@$!#]v'={!#ok+!#;T%3Q!#}p$!#Q#%!#4U3!#Pv$!}0+Q!|`0R!#4IG!+VT<p+!$]v$>!&$>%>b!#4IF!sX$!/NL$Q>cQ!w\1!#4I:!s[$!+]A$Q>d!#4I6c!#4I=O!#4I-aO!#4I=`!#4IB!+b&1!vg%d!#4I%e!#4I?a!#4IY@!#4I9e!tI$p!#4S~!#4S3!#4IA!+p81>e!#4I?a!#Ps9>^!z9%!~s$O2!s$S!s^$zQ2^Q=uQ=!&Pk18p+01f!#3\0f!#3\>f!#3\0f!#3\-bO2S>fO!#3\:!+eP'2B!#3\9!+X+$!s0$!#3\9d!sH+!+ex$S>!$b51!tV&Q!#3t1R!w#&!#3\%a!#3\-JQ!#3b'13Q>:!#jr+!#3\+bQ!#AQ'!#3h4>!-'\+p!$1t$!{s-!+c2G!$ST0!#3\3PO3S>!#{7%>!#{7G!sX$!#{7%>iQ!w\1!#3\:!s[$!+<_$Q>j!#3\6e!#3\=Q!#3\-cO!#3\=b!#3\B!$f|%!#3\0!+cU%>k!#3\?c!#3\YB!#3\9g!tI$p!#3f~!#3f3!#3\A`!v<1>k!#3\?c!#]QMcO3S>!,nr2>!,nr'=wO2!s$SQ=uQ>8g00WVS>m!z:-8p+01hO1O2S>n!#4'+h!#4'%S>oO!#4-6!sX&p!#41+h!#41-dO2S>qO2S>rO2S>!+bA-!#47+!t,$t!#4:%!+eb$S>uO2S>!+E0/p+01gO2S>w!~p&!+R6%>xO2S>!&8-3fO2S>z!sQ&!+fA%>{O2S>!%=3/!tt+}Q>!t+$!&-L-R!wx&S?0!#4X%cQ1VO2S?1O2S?!#4^$WQ!#4d'13Q>K!#kz+[O2S?3O2S?4Q13Q!#y'$!#O=%!#4p3!#O1$!}K+U!|{0V!#4dBS?!#x3$!$T#/!#4g3RO3S?6O2S?7Q1<Q?!&p@$S?8O2S?!#mn/!#4p3!sa$:O2S?;Q14Q?:Q!xF$?<O2S?!,:n'!#4y:!sd$>O2S??!tG$!#dh$S?@O2S?A!#4</g!#5&%S?B!#5,6S!#5,-!+P^$?!#b]&?DO2S?!$b`$!sx-d!#56%S?F!}{<!+\S1!w<%h!#59$?G!#59?eO2O3S?H!tS'!%t/$!#5?JD!#5?9i!tO$p!#5I~!#5I3!#5?$S?J!vE<!+j]1?G!#5B?!v8&K!v8'!#=-$!#5H>eO3S?MO3S?!%:K$!#5K&?!$Ks&S?OQ>7O2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?!}[$WO2S?XO2S?YO2S?ZO2S?!}J$\O2S?]O2S?^O2S?_O2S?`O2S?aO2S?bO2S?!~T$dO2S?eO2S?fO2Q>mQ>nQ>op!#j}'O4!s;$sQ?f!s/$pQ>!vE$!#|;%!sD%vQ?e!s/$tQ>up!#SR'!sD&yQ?d!s/$wQ>xp!$cR%!sA%|Q?c!s/$zQ>{f{fz!s>&~Q?b!s/$}Q>gfwfv!s>%?2Q?a!s/$0Q?1fsfr!sV&WQ?`!s/$UQ>Vfofn!s>&JQ?_!s/$HQ>Ifkfj!sn&4Q?^!s>$KQ?3fgff!s>%=wQ?]!s/$uQ=vfcfb!s>&zQ?\!s/$xQ=yf_f^!s>&bQ?[!s/$`Q=af[fZ!s>&eQ?Z!s/$cQ=dfWfV!s>&RQ?Y!s/$PQ=QfSfR!tv&YQ?X!s>$fQ>XfOfN!tv&5Q?WfM!s@$?Q?V!s/$=Q=>fIfH!sI&9Q?U!s/$7Q?8fEfD!s>&=Q?T!s/$;Q?<fAf@!s>&EQ?S!s/$AQ?D!s/$?Q?@f9f8O4Q?Bf=f0O1Q?Cf0i223H50pB2122i233H48pB0123!sq&IQ?RQ?Ff<!sY%Hf!sR&!sK%!sI$LQ?QQ?Jf8!sI%K!sI6NQ?Pf5!s1$OQ>7f!s<$>5Q>6f1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/S6$!0-S,!0-5$1MfFO!0Gy%fE!s0%!0-=-1Mf?!sF+=!sF&!$>[$Mf:!s@+9!s0+8!s0+7!s0+6!s^&!0-Y,1Mf3!s<&!0-]93:!s+$3!s+$4Q1Mf<O!0??U!-QE1!0Qn6Q38O4S?gO1S?!#V%%?h!#Zf8Q!sL%!#Uu%?i!#F^$!0Er6!sz%jO2S?kO!#Zv6Q1K!st&!,[Z%?!%M_/!0P|7!s{%m!vw'!0P|638!0K#3?!#W?%?j!uK5!0P|7!t5%!-~d%?!++m-!0P|8!tB-!0P|7!tb6!0P|5!tD%!&$6%?o!#\2,!0P|8!tD1]!sFB^!sFB_!sFB`!uLHa!uL:!+mA%?!&lq3!0P|638O!0P|,?!&m0G!0P|8!tq7!#Pv,!0Nw6!t~%qO3S?!&mc%?!&mcCQ!sV%!&md%?sQ!{Y1!#Px6!sY&!%0J%?!%0J3Q?!+[0:!0dgIdQ3IO5S?u!0PQ@?uO4S?vO!#_Z9!|B$!#_X<!0PQ6!t@$!#QX1!~&7?uO!0PQ%?!%>L<Q?v!#\s039!tW:{!tWF?!%<n<!t74!#Ob;!0P<6!y~$3S?!&nT2?!&nT'!0P<8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZmPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;;4!~y72f3O5O4ei2~2H!xk%~!s+$1i301!s7$!#I0%}o").
Qed.

Lemma gz_ok_src_c3 : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** [wr_c3] for a handle whose pending input starts at [in] itself and fits in [size], when the fields
    [wr_api] reads otherwise are a handle's with [wr_c3] and buffers. *)
Lemma wr_c3_in0_c3 : forall (g g' : G), wr_c3 g -> g_size g <> 0 ->
  g_mode g' = g_mode g -> g_size g' = g_size g -> g_want g' = g_want g -> g_direct g' = g_direct g ->
  b_ptr (g_out g') = b_ptr (g_out g) ->
  s_z (g_strm g') = s_z (g_strm g) -> g_err g' = g_err g -> g_msg g' = g_msg g -> x_next (g_x g') = x_next (g_x g) ->
  s_nout (g_strm g') = s_nout (g_strm g) -> s_aout (g_strm g') = s_aout (g_strm g) ->
  s_src (g_strm g') = SrcIn 0 -> 0 <= s_ain (g_strm g') <= g_size g' -> wr_c3 g'.
Proof.
  intros g g' (Hs & Hw & Hf) Hsz Em Esz Ewt Ed Eo Ez Ee Emsg Ex En Ea Esrc Hain.
  assert (Eoff : in_off g' = 0) by (unfold in_off; rewrite Esrc; reflexivity).
  split; [intros _; exists 0; exact Esrc|]. split; [| intros _ _; exact Eoff].
  intros Hm'. rewrite Em in Hm'. destruct (Hw Hm') as (Hfr & Hroom & Hsrc & Hmsg & Hout & _ & Hszw).
  split; [split; [intros E; exfalso; apply Hsz; rewrite <- Esz; exact E | rewrite Ed, Eo, Ez; exact (proj2 Hfr)]|].
  split; [intros _ _; rewrite Eoff; lia|].
  split; [exists 0; exact Esrc|].
  split; [unfold msg_ok; rewrite Ee, Emsg; exact Hmsg|].
  split; [unfold out_ok, comp_live; rewrite Ex, En, Ea, Esz, Em, Ed; exact Hout|].
  split; [intros _; exact Eoff|].
  rewrite Esz, Ewt. exact Hszw.
Qed.

Lemma pin_in0_c3 : forall (g : G) inp, s_src (g_strm g) = SrcIn 0 -> s_ain (g_strm g) = 0 ->
  g_mode g = GZ_WRITE ->
  (g_size g <> 0 ->
     match s_src (g_strm g) with
     | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g)))
                    \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
     | SrcUser _ _ => True
     end)
  /\ (g_size g = 0 -> s_src (g_strm g) = SrcIn 0 /\ s_ain (g_strm g) = 0).
Proof.
  intros g inp Es Ea _. split.
  - intros _. rewrite Es. left. split; [lia|]. split; [lia|]. unfold zlen. lia.
  - intros _. split; assumption.
Qed.

Lemma ni_pin_of_fields_c3 : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (_ & _ & _ & _ & _ & _ & _ & _ & H9) Hm Hs.
  exact (proj1 (H9 Hm) Hs).
Qed.

(** gz_ok's 26th conjunct (r59 gzok26). *)
Lemma again_of_ok_c3 : forall g : G, gz_ok g -> in_int (g_again g).
Proof.
  intros g H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                             & _ & _ & H). exact H.
Qed.

Lemma srcin_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & Hs & _). exact Hs. Qed.

Lemma szw_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & _ & Hz). exact Hz. Qed.

(** [wr_c3] back from an internal write call ([w_back], [res_w]'s invariants), with the flat clause. *)
Lemma wr_c3_back_c3 : forall (g g' : G), w_back g g' -> wr_c3 g -> room_ok g -> fresh_ok g' -> msg_ok g' ->
  out_ok g' -> flat_in g' -> wr_c3 g'.
Proof.
  intros g g' (Em & _ & Hsr & Hsi & Hsw) (Hs & Hw & _) Hr Hfr Hmsg Hout Hfl. destruct (Hsr Hs Hr) as [Hs' Hr'].
  split; [exact Hs'|]. split; [| exact Hfl].
  intros Hm. assert (Hm0 : g_mode g = GZ_WRITE) by (rewrite <- Em; exact Hm).
  destruct (Hw Hm0) as (_ & _ & Hsrc0 & _ & _ & _ & Hsz0).
  split; [exact Hfr|]. split; [exact Hr'|]. split; [exact (Hsi Hsrc0)|].
  split; [exact Hmsg | split; [exact Hout| split; [exact (Hfl Hm) | exact (Hsw Hsz0)]]].
Qed.

(** The z_stream's [next_in] (at [file + 128]) is [in + next_in - in]: C sets it to [in] when nothing is
    pending, which [GzRel.gz_fields] does not record then. *)
Definition ni_at (file : Z) (g : G) (ms : machine_state) : Prop :=
  rw_cells psegs (ms_mem ms) (file + 136) [C8 (Z_to_bv 64 (in_addr g + in_off g))].

(** A va_list at or above [sp], in memory unchanged at and above [sp], is still there, and above a lower sp. *)
Lemma vargs_agree_c3 : forall (m m' : mem) sp sp' VA slots args,
  vargs psegs m sp VA slots args -> (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> sp' <= sp ->
  vargs psegs m' sp' VA slots args.
Proof.
  intros m m' sp sp' VA slots args (BY & HVA & HA) Hab Hsp. split; [|split; [lia|]].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hab. lia.
  - clear BY. revert slots HA. induction args as [|a args IH]; intros slots HA; [exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [H1 H2]. split; [|apply IH; exact H2].
    destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
    destruct H1 as (slack & BS & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
    eapply bytes_at_agree; [exact BS|]. intros x Hx. apply Hab. lia.
Qed.

Lemma zx32_wz_c3 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** [in]'s bytes replaced by as many: the handle owns the same, its fields keep their ranges. *)
Lemma owned_set_inb_c3 : forall (g : G) l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_inb l g)) = owned dblocks iblocks (Some g).
Proof. intros g l E. unfold owned, gz_allocs, gz_owned, buf_allocs, set_inb, set_in. cbn. rewrite E. reflexivity. Qed.

Lemma gz_ok_set_inb_c3 : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof. intros g l H E. unfold gz_ok in *. unfold set_inb, set_in. cbn. rewrite E. exact H. Qed.

Lemma fields_set_inb_c3 : forall (g : G) l inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> zlen l = zlen (b_data (g_in g)) ->
  gz_fields addr (set_inb l g) inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g l inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) El.
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 _)))))))).
  intros Hm. destruct (F9 Hm) as [Fa Fb]. split; [|exact Fb].
  intros Hs. specialize (Fa Hs). unfold set_inb, set_in. cbn [g_in b_data g_strm]. rewrite El. exact Fa.
Qed.

(** What a callee keeps: cells and byte arrays inside one kept interval. *)
Lemma rw_cells_keeps_c3 : forall K (m m' : mem) A cs lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (cells_size cs) <= hi -> rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof. intros K m m' A cs lo hi HK Hin H1 H2 H. eapply rw_cells_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma u8arr_keeps_c3 : forall K (m m' : mem) A bs lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (length bs) <= hi -> u8arr psegs m A bs -> u8arr psegs m' A bs.
Proof. intros K m m' A bs lo hi HK Hin H1 H2 H. eapply u8arr_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma owned_ain_src_inb_c3 : forall (g : G) a v l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_ain a (set_src v (set_inb l g)))) = owned dblocks iblocks (Some g).
Proof. intros g a v l E. rewrite <- (owned_set_inb_c3 g l E). reflexivity. Qed.


(** [wr_c3] and [vp_rel] give the API's post for a write handle. *)
Lemma vp_res_api : forall gE g' (file v : Z) (s' : St) (m' : mem) (a0' : word),
  g_mode gE = GZ_WRITE -> wr_c3 g' -> vp_rel gE g' -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (Some g', v) s' m' a0' ->
  res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX file (Some g', v) s' m' a0'.
Proof.
  intros gE g' file v s' m' a0' Hm Hwi (Em & Efd & Hu & Hx) Hv Hres.
  assert (Hm' : g_mode g' = GZ_WRITE) by (rewrite Em; exact Hm).
  pose proof (proj1 (wr_c3_api g' Hm') Hwi) as Ha.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; discriminate|].
  intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|]. split; lia.
Qed.

(** A handle gzvprintf returns unchanged: the API's post with its own invariant. *)
Lemma vp_res_same : forall (f : option G) (file v : Z) (s' : St) (m' : mem) (a0' : word),
  api_ok f -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (f, v) s' m' a0' ->
  res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f SN_TEXT_MAX file (f, v) s' m' a0'.
Proof.
  intros f file v s' m' a0' Ha Hv Hres.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; exact E|]. intros g g' E1 E2. rewrite E1 in E2. injection E2 as <-.
  split; [reflexivity|]. split; [reflexivity|]. unfold SN_TEXT_MAX. split; lia.
Qed.

(** The API invariant of a handle is its [wr_c3], in either mode. *)
Lemma wr_c3_of_api : forall g : G, api_ok (Some g) -> wr_c3 g.
Proof.
  intros g Ha. destruct (Ha g eq_refl) as (Hs & Hw & _). split; [exact Hs|]. split; [exact Hw|].
  intros Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & Hfl & _). exact Hfl.
Qed.

(** The epilogue (0x18150, zlib 1.4): restore ra and s0..s4, return; a0 already set. *)
Lemma vp_epi0 : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c s m lo
    (O0 : list (ptr * Z)) (rr : A) (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop) s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  (exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r20 t3 t4 t5 t6 : word) (F' : bvmap 5 word)
          (fc' : bv 32) (m' : mem),
     ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                   r18 r19 r20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 0x18254) fc' None m' (seg_rom psegs)
     /\ frm0 fc' /\ env c s' m' (O' rr) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m m' sp []
     /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\ R rr s' m' a0) ->
  evt psegs (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] O' R rr s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Hfc & Henv' & Hfr & FR & HR).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hpop : env c s' m' (O' rr) sp tp lo).
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 48) with 48 in Hs2. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  do 8 zstep.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Hpop|]. split; [exact Hfr|]. split; [apply keeps_nil| exact HR].
Qed.

(** The epilogue with a write handle: return [v] with the handle [g']. *)
Lemma vp_epi : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) v g'
                      s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  g_mode gE = GZ_WRITE -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18254
        (fun _ _ _ _ _ a0 _ _ => a0 = gzw v) g' s' ms' ->
  evt psegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', v) s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 HmE Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  unfold vp_Q. eapply vp_epi0; [exact Henv | exact Hlo | exact Hlo0 |].
  do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. apply (vp_res_api gE g' file v s' _ _ HmE Hwi Hvr Hv). split; [exact Ha0 | exact Hf].
Qed.

(** The epilogue with the entry's handle unchanged (any mode). *)
Lemma vp_epi_same : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g (O0 : list (ptr * Z)) v
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  api_ok (Some g) -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x18254
        (fun _ _ _ _ _ a0 _ _ => a0 = gzw v) g s' ms' ->
  evt psegs (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g, v) s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 Hapi Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  unfold vp_Q. eapply vp_epi0; [exact Henv | exact Hlo | exact Hlo0 |].
  do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. apply (vp_res_same (Some g) file v s' _ _ Hapi Hv). split; [exact Ha0 | exact Hf].
Qed.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed
    from the entry, the saved registers and the memory at and above the entry sp unchanged. *)
Lemma vp_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W (ra s0 s1 s2 s3 s4 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s4. intros Henv Hfr FR Hab Esp MU Hsub WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at the frame's sp. *)
Lemma vp_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 s1 s2 s3 s4 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -48)) [] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s4. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** The handle's err (0x1814c, zlib 1.4: lw a0,120(s0)), then the epilogue. *)
Lemma vp_err_exit : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g'
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo -> g_mode gE = GZ_WRITE ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) g' s' ms' ->
  evt psegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', g_err g') s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 HmE H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Hr8 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  subst r8.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. rewrite sx32_wz by lia.
  eapply vp_epi; [exact Henv | exact Hlo | exact Hlo0 | exact HmE | lia |].
  unfold vp_at. do 24 eexists. split; [reflexivity|].
  split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
Qed.


(** The handle of a [vp_at] state is [gz_ok]. *)
Lemma vp_at_gzok : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms',
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms' -> gz_ok g'.
Proof.
  intros until ms'. intros H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & _ & _ & _ & _ & _ & _ & Hf & _).
  exact (proj1 (proj2 Hf g' eq_refl)).
Qed.

(** gz_ok's [in] length for a write handle with its buffers. *)
Lemma gz_ok_inlen_w : forall g : G, gz_ok g -> g_size g <> 0 -> g_mode g = GZ_WRITE -> zlen (b_data (g_in g)) = 2 * g_size g.
Proof.
  intros g H Hs Hm.
  pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hil & _).
  rewrite (Hil Hs), Hm. reflexivity.
Qed.

(** After the first vacate (zlib 1.4), the error / retry tests: a set error with no retry pending returns it
    (0x18150, a0 the error); otherwise on to 0x180c8 with s3 as it was ([   ]). *)
Definition vp_V1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g' : G) (R19 : word) (s' : St) (ms' : machine_state) : Prop :=
  if negb (g_err g' =? Z_OK) && (g_again g' =? 0)
  then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18254
         (fun _ _ _ _ _ a0 _ _ => a0 = gzw (g_err g')) g' s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181cc
         (fun r8 r9 r18 r19 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm /\ r19 = R19)
         g' s' ms'.

(** The first vacate's result (zlib 1.4, base: no stall): the handle's size, mode, position kept, and either the
    handle unchanged or nothing pending from [in]'s start; then the tests ([vp_V1]), s3 the old next_in when input
    is pending. *)
Definition vp_JV (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g1 : G) (r : G * bool) (s' : St) (ms' : machine_state) : Prop :=
  snd r = false /\ g_size (fst r) = g_size g1 /\ g_mode (fst r) = g_mode g1 /\ gz_used (fst r) = gz_used g1
  /\ x_pos (g_x (fst r)) = x_pos (g_x g1)
  /\ (fst r = g1 \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
  /\ exists R19 : word, (s_ain (g_strm (fst r)) <> 0 -> R19 = Z_to_bv 64 (in_addr (fst r) + in_off (fst r)))
       /\ vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE (fst r) R19 s' ms'.

(** 0x180bc: a set error; [again] (lw a1,76(s0)); s4 = 1, so no stall; [again] 0 returns the error. *)
Lemma vp_tBC : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) -> g_err g' <> Z_OK ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181c0
        (fun r8 r9 r18 r19 r20 a0 _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1 /\ a0 = Z_to_bv 64 (g_err g'))
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag Herr H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20 & Ea0) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20 a0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  pose proof (Hag g' Hgok) as Hag0. unfold in_int in Hag0.
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  apply head_again_c4 in Hhead.
  (* lw a1,76(s0); beqz s4; beqz a1 *)
  zstep. rewrite sx32_wz by lia. zstep. first [if_lit | brf K4]. zstep. brf K5.
  - (* again = 0: return the error *)
    apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with true.
    2:{ symmetry. apply andb_true_intro. split.
        - apply negb_true_iff. apply Z.eqb_neq. exact Herr.
        - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K5. rewrite Z.land_ones in K5 by lia.
          apply (mod64_int_eq_l _ _ K5); lia. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* a retry pending: on *)
    apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with false.
    2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply K5. rewrite E. reflexivity. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x180b4 (lw a0,120(s0); beqz a0): no error goes on to 0x180c8, an error to the retry test. *)
Lemma vp_tB4 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181b8
        (fun r8 r9 r18 r19 r20 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1)
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  pose proof (keep_intro _ Hhead) as KHhead.
  unfold gz_head in Hhead.
  (* lw a0,120(s0); beqz a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* no error *)
    assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* an error: 0x180bc *)
    assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R19 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x18174 (lw a0,120(s0); bnez a0; j 0x180c8), after the vacate's gz_comp and next_in = in. *)
Lemma vp_t174 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18278
        (fun r8 r9 r18 r19 r20 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1)
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  (* lw a0,120(s0); bnez a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* an error: 0x180bc *)
    assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R19 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* no error: j 0x180c8 *)
    assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    zstep.
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.


(** GzWrite.gzvprintf (zlib 1.4) from [next] on, for the handle [g2] (next_in set). *)
Definition vp_body14 (fmt : list Z) (args : list gz_arg) (g2 : G) : M St (option G * Z) :=
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match gvsnprintf gops fmt args with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

(** The same after vsnprintf, for the handle [g3] ([in] holding the text) and the text's length. *)
Definition vp_tail14 (g3 : G) (len : Z) : M St (option G * Z) :=
  let nx := in_off g3 + s_ain (g_strm g3) in
  let sz := g_size g3 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget (b_data (g_in g3)) (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

Lemma vp_body_tail14 : forall fmt args g2 out, gvsnprintf gops fmt args = Some out ->
  vp_body14 fmt args g2
  = vp_tail14 (set_inb (lput (lset1 (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2) + g_size g2 - 1) 0)
                                    (in_off g2 + s_ain (g_strm g2)) 0)
                             (in_off g2 + s_ain (g_strm g2))
                             (firstn (Z.to_nat (Z.min (zlen out) (g_size g2 - 1))) out ++ [0])) g2) (zlen out).
Proof. intros fmt args g2 out H. unfold vp_body14, vp_tail14. rewrite H. reflexivity. Qed.

(** From 0x18108 (zlib 1.4: vsnprintf's length in a0, [next] in s3) to the return: a zero or truncated text
    returns 0; otherwise [avail_in] and [x.pos] grow by the length, gz_vacate (no stall: base), the error / retry
    tests, the length. *)
Lemma vp_j4 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g3 len
                     st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  0 <= len <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1820c
        (fun r8 _ _ r19 _ a0 _ _ => r8 = Z_to_bv 64 file /\ a0 = Z_to_bv 64 len
                                    /\ r19 = Z_to_bv 64 (in_addr g3 + (in_off g3 + s_ain (g_strm g3))))
        g3 st ms ->
  g_size g3 <> 0 -> g_mode g3 = GZ_WRITE -> gz_used g3 <= gz_used gE -> x_pos (g_x g3) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g3) = SrcIn 0 -> g_size g3 <= 32256 -> ni_at file g3 ms ->
  (len < g_size g3 -> lget (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) = 0) ->
  wr_ok s (g_fd gE) ->
  implM psegs (vp_tail14 g3 len) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hlast Hwok.
  assert (Hoff : in_off g3 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Eb0 & Er19) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b0 r19.
  assert (HmE : g_mode gE = GZ_WRITE) by (destruct Hvr1 as (E & _); rewrite <- E; exact Hmd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _).
  destruct (Hwa Hmd) as (Hfrs3 & Hroomw0 & _ & Hmsg3 & Hout3 & _).
  assert (Hroomw : in_off g3 + s_ain (g_strm g3) <= g_size g3).
  { destruct (Z.eq_dec (s_ain (g_strm g3)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g3)) = 2 * g_size g3) by exact (gz_ok_inlen_w g3 Hgok1 Hsz Hmd).
  assert (Eia : in_addr g3 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  rewrite Eia.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * g_size g3 <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g3 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1.
  clear Hfields1 Hmem1 Hz1.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* next_in is [in] *)
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. rewrite Eia, Hoff, Z.add_0_r in Hni.
  pose proof (rw_cells_C8_same_c3 m1 (file + 136) _ _ _ Hzs1 Hni) as Eni. rewrite Eni in Hzs1. clear Hni.
  rewrite Hoff in Hroomw.
  unfold vp_tail14. cbv zeta.
  unfold implM. apply impl_from_evt.
  unfold SN_TEXT_MAX in Hlen, Hps.
  (* beqz a0: vsnprintf's 0 returns 0 *)
  zstep. brf K0.
  { assert (E0 : len = 0) by (first [lia | kclean K0; lia]). subst len.
    ileave. cbn [orb Z.eqb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (E0 : len <> 0) by (first [lia | kclean K0; lia]). clear K0.
  (* lw a1,40(s0); bgeu a0,a1: a truncated text returns 0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K1.
  { (* size <= len: li a0,0; j 0x18150 *)
    zstep. zstep.
    ileave. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
    replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (len >=? g_size g3) with true by (symmetry; apply Z.geb_le; first [lia | kclean K1; lia]).
    cbn [orb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (K1' : len < g_size g3) by (first [lia | kclean K1; lia]). clear K1. rename K1' into K1.
  (* len < size: next[size - 1], the NUL either way *)
  pose proof Kmem1 as Hm. unfold keep in Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
  rewrite (split3_c3 (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) 1) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin.
  apply u8arr_app_c3 in Hin. destruct Hin as [_ Hin].
  apply u8arr_app_c3 in Hin. destruct Hin as [HB _].
  rewrite lsub1_c3 in HB by lia. rewrite (Hlast K1) in HB.
  rewrite gz_bytes_length_c3, length_firstn in HB.
  replace (inp1 + Z.of_nat (Init.Nat.min (Z.to_nat (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
                                         (length (b_data (g_in g3)))))
    with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) in HB by (unfold zlen in Hdl; lia).
  cbn [gz_bytes map] in HB. apply rw_C1_of_u8arr_c3 in HB.
  (* add a1,a1,-1; sll; srl; add a1,s3,a1 *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- context [Z_to_bv 64 (?e + Z.land (g_size g3 + -1) 4294967295)] =>
    replace (e + Z.land (g_size g3 + -1) 4294967295) with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; lia)
  end.
  remember (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) as Ab2 eqn:EAb2.
  (* lbu a1,0(a1); beqz a1: on to 0x18180 *)
  zstep. zstep. first [if_lit | br Kz].
  (* lw a1,144(s0); ld a2,16(s0); add a1,a1,a0 *)
  zstep. rewrite sx32_wz by lia. zstep. zstep.
  pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1. pose proof (keep_intro _ Hf1) as KHf1.
  clear FR1 Hab1 Hf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(file, file + 184)] mm) as MUh; pose proof (wmono_refl psegs mm) as WMh end.
  (* sw a1,144(s0); mv s1,a0; add a0,a2,a0; sd a0,16(s0): avail_in += len, x.pos += len *)
  zstep. zstep. zstep. zstep.
  set (g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)).
  unfold keep in Kfields1, Kmem1, Kz1, KFR1, KHab1.
  pose proof Kmem1 as Hm0. destruct Hm0 as (Hin0 & _). specialize (Hin0 Hsz).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hin4 : u8arr psegs mm inp1 (gz_bytes (b_data (g_in g3))))
  end.
  { eapply u8arr_transport; [exact Hin0 | exact MUh | exact WMh |]. rewrite gz_bytes_length_c3. cbn.
    split; [| exact I]. unfold zlen in Hdl. lia. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hrel4 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g3)) g4)
  end.
  { eapply (gz_rel_hzin_c3 psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
              m1 _ g3 g4 nxt1 inp1 outp1 start1 skip1 ni1 inp1 no1 ti1 to1 how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21
              nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - rewrite <- Hfile1. eapply munch_weaken; [| exact MUh]. intros x Hx. cbn in Hx |- *.
      unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. split; [lia | exact I].
    - exact WMh.
    - rewrite <- Hfile1. unfold gz_head. exact Hhead1.
    - rewrite <- Hfile1. unfold zs_head, GZ_OFF_STRM. exact Hzs1.
    - destruct Kfields1 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
      refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))).
      + intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. lia.
      +
        intros _. split.
        * intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. left.
          split; [lia|]. split; [lia|]. unfold zlen. lia.
        * intros E. exfalso. exact (Hsz E).
    - exact Hin4.
    - intros _. exists 0. split; [exact Hs0|]. change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len).
      change (b_data (g_in g4)) with (b_data (g_in g3)). lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf4 : gzf' st mm file (Some g4))
  end.
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel4] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_pos_c3; [apply gz_ok_ain_c3; [exact Hgok1 | lia] | cbn; lia] | split; [exact Hnz1 | exact Hhi1]]. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g3)) sp tp lo [(file, file + 184)]
                ra s0 s1 s2 s3 s4 Henv1 Hfr1 KFR1 KHab1 Esp MUh) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
      rewrite <- Hfile1 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
    | exact WMh | assumption | ]
  end.
  (* mv a0,s0; jal gz_vacate *)
  zstep. zstep. ileave.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
  replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (len >=? g_size g3) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  rewrite (Hlast K1).
  cbn [orb negb Z.eqb].
  rewrite gbind_mbind.
  eapply implM_bind.
  { pose proof (Hvac g4 file) as HV. unfold call_contract, GZ_VACATE_PC in HV.
    eapply HV.
    - exact Hmd.
    - exact Hsz.
    - cbn. lia.
    - cbn. lia.
    - split; [intros E; exfalso; exact (Hsz E) | exact (proj2 Hfrs3)].
    - exact Hmsg3.
    - exact Hout3.
    - intros _. exists 0. exact Hs0.
    - exact Henv2.
    - split; [exact Hf4|]. split; [reflexivity|].
      destruct Hvr1 as (_ & Efd & _). change (g_fd g4) with (g_fd g3). rewrite Efd.
      exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok).
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros [g5 vr5] st5 ms5 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 & Ems &
                     Hfc5 & Henv5 & Hfr5 & Hkp5 & HR5).
  subst ms5.
  destruct HR5 as (Ea0 & Evr & Hf5 & Hfrs5 & Hmsg5 & Hout5 & Hwb5 & Hus5 & Hsz5 & Hxp5 & Hdir5 & Hg5).
  cbn [fst snd] in *. subst e0 vr5.
  replace (ret_pc (Z_to_bv 64 98984)) with (Z_to_bv 64 98984) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st5 m _ m5 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr5 FR2 Hab2 Esp) as (Hfr6 & FR6 & Hab6).
  assert (Hwi5 : wr_c3 g5).
  { destruct Hg5 as [(-> & Hrm4) | (A0 & Es5)].
    - apply (wr_c3_in0_c3 g3 g4 Hwi1 Hsz); try reflexivity.
      + exact Hs0.
      + unfold in_off in Hrm4. change (s_src (g_strm g4)) with (s_src (g_strm g3)) in Hrm4. rewrite Hs0 in Hrm4.
        change (g_size g4) with (g_size g3) in Hrm4 |- *.
        change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len) in Hrm4 |- *.
        pose proof Hgok1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA3 & _).
        clear - Hrm4 Hlen HA3. lia.
    - split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
      intros Hm5. split; [exact Hfrs5|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
      split; [exists 0; exact Es5|].
      split; [exact Hmsg5 | split; [exact Hout5| split; [intros Ha; exfalso; exact (Ha A0)|]]].
      pose proof Hwb5 as (Em5' & _ & _ & _ & Hsw5). refine (Hsw5 _).
      assert (Hm3 : g_mode g3 = GZ_WRITE) by (change (g_mode g3) with (g_mode g4); rewrite <- Em5'; exact Hm5).
      exact (szw_of_c3 g3 Hwi1 Hm3). }
  assert (Hvr5 : vp_rel gE g5).
  { destruct Hwb5 as (Em5 & Efd5 & _). destruct Hvr1 as (V1 & V2 & V3 & V4).
    split; [rewrite Em5; exact V1|]. split; [rewrite Efd5; exact V2|].
    split; [rewrite Hus5; unfold g4, gz_used in *; cbn; unfold SN_TEXT_MAX; lia|].
    rewrite Hxp5. unfold g4. cbn. lia. }
  cbv beta iota.
  pose proof Hf5 as Hf5c. destruct Hf5c as [[Hfile5 Hrel5] Hok5]. destruct (Hok5 g5 eq_refl) as [Hgok5 _].
  pose proof (Hag g5 Hgok5) as Hag5. unfold in_int in Hag5.
  pose proof Hgok5 as Hgo5. gz_ok_parts Hgo5.
  destruct Hrel5 as (nxt5 & inp5 & outp5 & start5 & skip5 & ni5 & no5 & ti5 & to5 & how5 & eof5 & past5 & rst5 & ao5
                     & pad05 & pad15 & p15 & p25 & Hhead5 & _).
  apply head_again_c4 in Hhead5.
  unfold implM. apply impl_from_evt.
  (* beqz a0: no stall, 0x181d4 *)
  zstep. first [if_lit | brf Kv].
  (* lw a0,120(s0); beqz a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf Ke.
  - (* no error: 0x181e4, mv a0,s1; j 0x18150: the length *)
    assert (Hew : g_err g5 = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in Ke. rewrite Z.land_ones in Ke by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ Ke); lia. }
    zstep. zstep. ileave.
    rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
    split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
  - (* an error: lw a1,76(s0); beqz a1 *)
    assert (Hne : g_err g5 <> Z_OK) by (unfold Z_OK; intros E; apply Ke; rewrite E; reflexivity).
    zstep. rewrite sx32_wz by lia. zstep. brf Kg.
    + (* no retry: the error *)
      ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with true.
      2:{ symmetry. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. exact Hne.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in Kg. rewrite Z.land_ones in Kg by lia.
            apply (mod64_int_eq_l _ _ Kg); lia. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
      split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
    + (* a retry pending: the length *)
      zstep. zstep. ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with false.
      2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply Kg. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
      split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
Qed.

(** From 0x180d8 (zlib 1.4: [next_in] in s3, [avail_in] in a0) to the return. *)
Lemma vp_j3 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE Fm VA slots fmt args out
                     (O0 : list (ptr * Z)) g2 st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  fmt_in psegs m Fm VA fmt -> vargs psegs m (bv_unsigned sp) VA slots args ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181dc
        (fun r8 r9 r18 r19 _ a0 _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                       /\ r19 = Z_to_bv 64 (in_addr g2 + in_off g2)
                                       /\ a0 = Z_to_bv 64 (s_ain (g_strm g2)))
        g2 st ms ->
  g_size g2 <> 0 -> g_mode g2 = GZ_WRITE -> gz_used g2 <= gz_used gE -> x_pos (g_x g2) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g2) = SrcIn 0 -> g_size g2 <= 32256 -> ni_at file g2 ms -> wr_ok s (g_fd gE) ->
  implM psegs (vp_body14 fmt args g2) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hfmt Hva Hgv Hsh Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hwok.
  assert (Hoff : in_off g2 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Er9 & Er18 & Er19 & Eb0) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1
                  & Hvr1 & Hab1).
  subst r8 r9 r18 r19 b0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g2 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hmem1 as Hmm1. destruct Hmm1 as (Hin1 & _). specialize (Hin1 Hsz).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _). destruct (Hwa Hmd) as (_ & Hroomw0 & _).
  assert (Hroomw : in_off g2 + s_ain (g_strm g2) <= g_size g2).
  { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g2)) = 2 * g_size g2) by (rewrite (Hinlen Hsz), Hmd; reflexivity).
  assert (Eia : in_addr g2 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. pose proof (keep_intro _ Hni) as KHni. clear Hni.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1.
  pose proof Hva as Hva0. destruct Hva0 as (_ & HVA & _).
  pose proof (keep_intro _ Hva) as Kva. pose proof (keep_intro _ Hzs1) as KZs1. pose proof (keep_intro _ Hhead1) as KHead1.
  pose proof (keep_intro _ Hfmt) as Kfmt.
  clear Hfields1 Hmem1 Hz1 FR1 Hab1 Hva Hfmt.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* the byte next[size - 1] of [in] apart *)
  set (data := b_data (g_in g2)) in *. set (sz := g_size g2) in *. set (nx := in_off g2 + s_ain (g_strm g2)) in *.
  assert (Hk : 0 <= nx + sz - 1 < zlen data) by (unfold nx in *; lia).
  (* [in] in four: before next, next's window but its last byte, that byte, after the window *)
  rewrite (split4_c3 data nx sz) in Hin1 by (unfold nx in *; lia).
  rewrite !gz_bytes_app_c3 in Hin1.
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinA Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinW Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinB HinC].
  rewrite !gz_bytes_length_c3 in HinW, HinB, HinC.
  assert (L1 : Z.of_nat (length (firstn (Z.to_nat nx) data)) = nx) by (rewrite length_firstn; unfold zlen in *; lia).
  assert (L2 : Z.of_nat (length (lsub data nx (sz - 1))) = sz - 1).
  { pose proof (zlen_lsub_c3 data nx (sz - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Z2. unfold zlen in Z2. exact Z2. }
  assert (L3 : length (lsub data (nx + sz - 1) 1) = 1%nat).
  { pose proof (zlen_lsub_c3 data (nx + sz - 1) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Z3. unfold zlen in Z3. lia. }
  repeat rewrite gz_bytes_length_c3 in HinW. repeat rewrite gz_bytes_length_c3 in HinB. repeat rewrite gz_bytes_length_c3 in HinC.
  rewrite L1 in HinW, HinB, HinC. rewrite L2 in HinB, HinC. rewrite L3 in HinC. change (Z.of_nat 1) with 1 in HinC.
  replace (inp1 + nx + (sz - 1)) with (inp1 + (nx + sz - 1)) in HinB by lia.
  replace (inp1 + nx + (sz - 1) + 1) with (inp1 + (nx + sz)) in HinC by lia.
  apply rw_cells_of_u8arr in HinB. rewrite gz_bytes_length_c3, L3 in HinB.
  pose proof (keep_intro _ HinA) as KHinA. pose proof (keep_intro _ HinW) as KHinW. pose proof (keep_intro _ HinC) as KHinC.
  clear HinA HinW HinC.
  unfold implM. apply impl_from_evt.
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. zstep.
  (* next = in + nx; next + size - 1 *)
  replace (in_addr g2 + in_off g2 + s_ain (g_strm g2) + Z.land (sz + -1) 4294967295) with (inp1 + (nx + sz - 1)).
  2:{ rewrite Eia. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
      unfold nx. lia. }
  replace (in_addr g2 + in_off g2 + s_ain (g_strm g2)) with (inp1 + nx) by (rewrite Eia; unfold nx; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(inp1 + (nx + sz - 1), inp1 + (nx + sz - 1) + 1)] mm) as MUb;
    pose proof (wmono_refl psegs mm) as WMb end.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * sz <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Hdl in D1. lia. }
  (* the byte's address as a variable, for the store tactics' address matching, with its value for their
     prover *)
  remember (inp1 + (nx + sz - 1)) as Ab eqn:EAb.
  zstep.
  (* the rest of [in] across the byte's store *)
  unfold keep in KHinA, KHinW, KHinC.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (HinA : u8arr psegs mm inp1 (gz_bytes (firstn (Z.to_nat nx) data)));
    [ eapply u8arr_transport; [exact KHinA | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L1; cbn; split; [lia | exact I] | ];
    assert (HinW : u8arr psegs mm (inp1 + nx) (gz_bytes (lsub data nx (sz - 1))));
    [ eapply u8arr_transport; [exact KHinW | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L2; cbn; split; [lia | exact I] | ];
    assert (HinC : u8arr psegs mm (inp1 + (nx + sz)) (gz_bytes (skipn (Z.to_nat (nx + sz)) data)));
    [ eapply u8arr_transport; [exact KHinC | exact MUb | exact WMb |];
      cbn; split; [lia | exact I] | ]
  end.
  clear KHinA KHinW KHinC.
  (* vsnprintf(next, size, format, va) *)
  zstep. rewrite zx32_wz_c3 by lia. zstep. zstep. zstep. zstep.
  (* the world after the byte's store, still the gz layer's own write *)
  assert (Hin_own : In (inp1, inp1 + zlen data) (fp_of addr (owned dblocks iblocks (Some g2)))).
  { cbn [owned gz_allocs fp_of map]. right. fold (fp_of addr (gz_owned dblocks iblocks g2)).
    rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). cbn [fp_of map fst snd]. left. rewrite <- Einp. reflexivity. }
  unfold keep in KFR1, KHab1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g2)) sp tp lo [(Ab, Ab + 1)]
                ra s0 s1 s2 s3 s4 Henv1 Hfr1 KFR1 KHab1 Esp MUb) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn; split; [| exact I]; pose proof (outside_mem _ _ _ x Hin_own Hx); lia
    | exact WMb | assumption | ]
  end.
  (* the window vsnprintf fills: its first size - 1 bytes and the NUL just stored *)
  set (bsW := lsub data nx (sz - 1) ++ [0]).
  lazymatch goal with HB : rw_cells _ ?mm Ab [C1 (Z_to_bv 8 0)] |- _ =>
    assert (HD : u8arr psegs mm (inp1 + nx) (gz_bytes bsW));
    [ unfold bsW; rewrite gz_bytes_app_c3; apply (proj2 (u8arr_app_c3 psegs _ _ _ _)); split; [exact HinW|];
      rewrite gz_bytes_length_c3, L2; replace (inp1 + nx + (sz - 1)) with Ab by lia; exact (u8arr_of_C1_c3 _ _ _ HB)
    | clear HB HinW ] end.
  assert (LW : zlen bsW = sz) by (unfold bsW; rewrite zlen_app_c3; unfold zlen at 2; cbn [length]; unfold zlen in *; lia).
  set (Kx := (file, file + 248) :: fp_of addr (rest_allocs dblocks iblocks g2)
             ++ [(inp1, inp1 + nx); (inp1 + nx + sz, inp1 + 2 * sz)]).
  assert (Hnx : 0 <= nx) by (unfold nx; lia).
  (* what vsnprintf keeps misses the window: the state block, the allocations after [in], [in] around the
     window *)
  assert (DJ : disj_all [(inp1 + nx, inp1 + nx + sz)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn; split; [lia | exact I] |].
    apply Forall_app. split.
    - apply Forall_forall. intros iv Hiv.
      pose proof (rest_sep_c3 addr dblocks iblocks g2 pin iv Hsz Epin Hdisj1 Hiv) as D.
      rewrite <- Einp in D. change (b_data (g_in g2)) with data in D. rewrite Hdl in D.
      cbn [disjoint_from] in D |- *. split; [lia | exact I].
    - apply Forall_cons; [cbn; split; [lia | exact I] |]. apply Forall_cons; [cbn; split; [lia | exact I] |].
      apply Forall_nil. }
  ileave.
  eapply implM_evt.
  { eapply implM_mret_evt_c3. rewrite <- gret_mret.
    pose proof (Hvsn (owned dblocks iblocks (Some g2)) (inp1 + nx) sz Fm VA bsW fmt slots args out Kx) as HV.
    unfold call_contract in HV.
    eapply HV.
    - lia.
    - exact LW.
    - exact Hgv.
    - exact Hsh.
    - exact Hlen.
    - exists pin, (zlen data). split.
      + cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). left. reflexivity.
      + rewrite <- Einp. lia.
    - exact DJ.
    - (* what vsnprintf keeps lies in the owned blocks: the state block, the other allocations, [in] *)
      unfold Kx. apply Forall_cons.
      + exists (g_self g2), GZ_STATE_SIZE. split; [cbn [owned gz_allocs]; left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile1. unfold GZ_STATE_SIZE. lia.
      + apply Forall_app. split.
        * apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin).
          exists p, k. split; [| cbn [fst snd]; lia].
          cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). right. exact Hin.
        * apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
            exists pin, (zlen data);
            (split; [cbn [owned gz_allocs]; right; rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin); left;
                     reflexivity|]);
            cbn [fst snd]; rewrite <- Einp; lia.
    - exact Henv2.
    - split; [exact HD|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold keep in Kfmt; eapply fmt_in_agree_c3; [exact Kfmt | lia | intros x Hx; apply Hab2; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      unfold keep in Kva. eapply vargs_agree_c3; [exact Kva | exact Hab2 | rewrite Esp; lia].
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros ms' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & Hc0 & HY).
  subst ms'. rewrite gzw_wz in Hc0. subst e0.
  replace (ret_pc (Z_to_bv 64 98828)) with (Z_to_bv 64 98828) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st m _ m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
  (* from the entry of 0x17f08 on, only the window changed *)
  assert (KK : keeps psegs Kx m1 m3).
  { eapply keeps_trans; [| exact Hkp3].
    eapply disj_all_keeps; [exact MUb | exact WMb |]. eapply disj_all_shrink; [exact DJ | lia | lia]. }
  (* the model's [in] after vsnprintf *)
  set (X := firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]) in *.
  assert (Hout0 : 0 <= zlen out) by (unfold zlen; lia).
  assert (LX : zlen X = Z.min (zlen out) (sz - 1) + 1).
  { unfold X. rewrite zlen_app_c3, zlen_firstn_c3 by (unfold zlen in *; lia). reflexivity. }
  replace (vp_body14 fmt args g2)
    with (vp_tail14 (set_inb (lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X) g2) (zlen out))
    by (symmetry; apply vp_body_tail14; exact Hgv).
  set (inb2 := lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X).
  assert (Einb : inb2 = firstn (Z.to_nat nx) data ++ lput bsW 0 X ++ skipn (Z.to_nat (nx + sz)) data).
  { unfold inb2, bsW. apply inb2_split_c3; lia. }
  assert (Zinb : zlen inb2 = zlen data).
  { rewrite Einb, !zlen_app_c3, zlen_firstn_c3, zlen_skipn_c3, zlen_lput_c3 by (try rewrite LW; lia).
    rewrite LW. lia. }
  assert (HinAll : u8arr psegs m3 inp1 (gz_bytes inb2)).
  { rewrite Einb, !gz_bytes_app_c3.
    apply (proj2 (u8arr_app_c3 psegs _ _ _ _)). split.
    { eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; left; reflexivity | lia
                             | rewrite gz_bytes_length_c3, L1; lia | exact HinA]. }
    rewrite gz_bytes_length_c3, L1.
    apply (proj2 (u8arr_app_c3 psegs _ _ _ _)). split; [exact HY|].
    rewrite gz_bytes_length_c3.
    replace (inp1 + nx + Z.of_nat (length (lput bsW 0 X))) with (inp1 + (nx + sz)).
    2:{ pose proof (zlen_lput_c3 bsW X 0 ltac:(lia) ltac:(lia)) as Z1. unfold zlen in Z1, LW. lia. }
    eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; right; left; reflexivity | lia
                           | rewrite gz_bytes_length_c3, length_skipn; unfold zlen in Hdl, Hk; lia | exact HinC]. }
  (* the handle with that [in] *)
  unfold keep in Kfields1, Kmem1, Kz1, KHead1, KZs1.
  assert (Hrel3 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2))
                    (set_inb inb2 g2)).
  { eapply (gz_rel_hzin_keeps_c3 psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
              m1 m3 g2 (set_inb inb2 g2) nxt1 inp1 outp1 start1 skip1 ni1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
              pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - eapply keeps_sub; [exact KK|]. apply not_outside_sub. unfold rest_ivs. apply Forall_cons.
      + exists (file, file + 248). split; [unfold Kx; left; reflexivity|]. cbn [fst snd]. rewrite <- Hfile1.
        unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia]. unfold Kx. right. apply in_or_app. left. exact Hiv.
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia
                                | rewrite gz_head_size; change (Z.of_nat 136) with 136; lia | exact KHead1].
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | unfold GZ_OFF_STRM; lia
                                | rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB; cbn; lia | exact KZs1].
    -
      exact (fields_set_inb_c3 g2 inb2 _ _ _ _ _ _ _ _ _ _ _ _ Kfields1 Zinb).
    - exact HinAll.
    - intros Ha. destruct (Hsrcw Ha) as [off Eo]. exists off. split; [exact Eo|].
      assert (Eio : in_off g2 = off) by (unfold in_off; rewrite Eo; reflexivity).
      change (zlen (b_data (g_in (set_inb inb2 g2)))) with (zlen inb2). rewrite Zinb.
      change (s_ain (g_strm (set_inb inb2 g2))) with (s_ain (g_strm g2)).
      assert (Enx : nx = in_off g2 + s_ain (g_strm g2)) by reflexivity. lia.
    - reflexivity.
    - reflexivity.
    - exact Zinb.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Hf3 : gzf' st m3 file (Some (set_inb inb2 g2))).
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel3] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_set_inb_c3; [exact Hgok1 | exact Zinb] | split; [exact Hnz1 | exact Hhi1]]. }
  eapply (vp_j4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE O0 (set_inb inb2 g2) (zlen out) st
            _ Hag Henv Hlo Hlo0 Hsp).
  - unfold SN_TEXT_MAX in *. lia.
  - unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; [reflexivity | rewrite <- Eia; reflexivity]]|].
    split; [exact Hfc3|].
    split; [rewrite owned_set_inb_c3 by exact Zinb; exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi1|]. split; [exact Hvr1|].
    exact Hab4.
  - exact Hsz.
  - exact Hmd.
  - exact Hus.
  - exact Hps.
  - exact Hs0.
  - exact Hszb.
  - unfold ni_at. cbn [ms_mem MS]. unfold keep in KHni.
    eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia | cbn; lia | exact KHni].
  - (* the window's last byte: the text's NUL when it fills the window, else the NUL stored first *)
    intros Hl. change (zlen out < sz) in Hl. change (lget inb2 (nx + sz - 1) = 0).
    rewrite Einb. rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3; lia).
    rewrite zlen_firstn_c3 by lia. replace (nx + sz - 1 - nx) with (sz - 1) by lia.
    rewrite lget_app_l_c3 by (rewrite zlen_lput_c3 by lia; lia).
    apply win_last_c3; [exact LW | lia | | lia | ].
    + unfold bsW. pose proof (lget_last_c3 (lsub data nx (sz - 1)) 0) as E. unfold zlen in E. rewrite L2 in E. exact E.
    + intros EX. unfold X.
      transitivity (lget (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0])
                         (zlen (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out))).
      * f_equal. rewrite zlen_firstn_c3 by lia. lia.
      * apply lget_last_c3.
  - exact Hwok.
Qed.

(** After gz_error(state, Z_OK, NULL) (zlib 1.4): at 0x18024, s0 the handle, s1 the va_list, s2 the format; the
    fields gz_init and gz_zero read kept. *)
Definition vp_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18128
    (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm) g' s' ms'
  /\ g_size g' = g_size gE /\ keeps_hd gE g'.

(** After [size]'s check (and gz_init): at 0x1803c with the handle, or at 0x1814c with gz_init's error. *)
Definition vp_J1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
                        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18140
         (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ keeps_hd gE (fst r).

(** After the skip check (and gz_zero): at 0x18054 with the handle, or at 0x1814c with gz_zero's error; on
    success, the position used not grown yet. *)
Definition vp_J2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
                        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18158
         (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ g_mode (fst r) = GZ_WRITE /\ gz_used (fst r) <= gz_used gE
       /\ x_pos (g_x (fst r)) + SN_TEXT_MAX <= POS_MAX.

(** From 0x1800c (zlib 1.4: the frame pushed, the entry tests passed: writing, and no error or a retryable one):
    gz_error(state, Z_OK, NULL), gz_init, gz_zero, the first vacate, the text, the second vacate. *)
Lemma vp_main : forall (g : G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  (forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
     gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g) ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> gz_room (Some g) SN_TEXT_MAX ->
  api_ok (Some g) -> g_mode g = GZ_WRITE -> not_writing g = false ->
  env c s m (owned dblocks iblocks (Some g)) sp tp lo ->
  fmt_in psegs m Fm VA fmt -> vargs psegs m (bv_unsigned sp) VA slots args -> wr_okf wr_ok s (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x18110
        (fun r8 _ _ _ _ _ a1 a2 => r8 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 Fm /\ a2 = Z_to_bv 64 VA) g s ms ->
  implM psegs (gzvprintf gops gfuel (Some g) fmt args) s
    (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros g file Fm VA fmt args slots out ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms
         Hag Hpin Hsrcin Hszw Hgv Hsh Hlen Hroom Hapi Hmw Hnw Henv Hfmt Hva Hwok Hlo Hsp HJ.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. pose proof Hst as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_error) as Hsn_e. pose proof (Hstk_nn FGz_init) as Hsn_i.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  pose proof (Hwok g eq_refl Hmw) as Hwok0.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Eb1 & Eb2) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b1 b2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
  pose proof (keep_intro _ Hfmt) as Kfmt. pose proof (keep_intro _ Hva) as Kva. clear Hfmt Hva.
  unfold implM. apply impl_from_evt.
  (* mv s2,a1; mv s1,a2; mv a0,s0; li a1,0; li a2,0; jal gz_error *)
  do 6 zstep. ileave.
  unfold gzvprintf. rewrite Hnw. cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
    unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
    pose proof Kmem1 as (_ & _ & _ & Hpth1 & _).
    assert (HA0 : 0 < addr (g_self g)) by lia.
    assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
    rewrite Hfile1 in Kzs1, Kz1.
    destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
    pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                  pad01 pad11 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 HAhi Hplen
                  (path_in_nomsg dblocks iblocks g) (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok
                  (msg_rng addr dblocks iblocks g Hrng1)) as EC.
    cbv zeta in EC. unfold call_contract in EC.
    pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
    eapply implM_mono.
    { change (Z_to_bv 64 96308) with (Z_to_bv 64 (gzio_pc FGz_error)).
      eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc1].
      - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpth1) Hpath)|].
        split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (w0 & w1 & w2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
    destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
    pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
    replace (ret_pc (Z_to_bv 64 98600)) with (Z_to_bv 64 98600) by (apply bv_eq; vm_compute; reflexivity).
    destruct (vp_call_step c s s st2 m m1 m2 sp ra s0 s1 s2 s3 s4 Hfr1 Hfr2 FR1 Hab1 Esp) as (Hfr3 & FR3 & Hab3).
    pose proof (rel_err0_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
                  _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                  pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
    rewrite <- Hfile1 in Hrel2.
    assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
    { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
      split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
      unfold GZ_STATE_SIZE. split; lia. }
    assert (Hwi2 : wr_c3 (set_msg None (set_err err' (set_have have' g))))
      by exact (wr_c3_of_api _ (api_ok_err0 g have' err' Hmw Hapi)).
    unfold vp_E. split; [| split; [reflexivity | repeat split]].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; reflexivity]|]. split; [exact Hfc2|]. split; [exact Henv2|].
    split; [exact Hfr3|]. split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hwi2|].
    split; [| exact Hab3].
    split; [reflexivity|]. split; [reflexivity|]. split; [unfold gz_used; cbn; unfold SN_TEXT_MAX; lia | cbn; lia]. }
  intros gE1 st1 ms1 HE. destruct HE as (HE & EszE & HkE).
  pose proof (gz_room_ok g SN_TEXT_MAX Hgok Hroom) as Hrm.
  assert (HmE1 : g_mode gE1 = GZ_WRITE) by (destruct HkE as (E & _); rewrite E; exact Hmw).
  rewrite gbind_mbind.
  (* gz_init when size is 0: at 0x1803c with the handle, or at 0x1814c with gz_init's error *)
  eapply implM_bind with (Q1 := vp_J1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { destruct HE as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                    & v5 & v6 & F2 & fc2 & m2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                    & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 gE1 eq_refl) as [HgokE _].
    pose proof HgokE as HgE. gz_ok_parts HgE.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    (* lw a0,40(s0); bnez a0 *)
    zstep. rewrite sx32_wz by lia. zstep. brf Ks.
    - (* size <> 0 *)
      ileave. replace (g_size gE1 =? 0) with false.
      2:{ symmetry. apply Z.eqb_neq. intros E. apply Ks. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret. apply evt_done. unfold vp_J1. cbn [fst snd]. change (0 =? -1) with false.
      cbv iota.
      split; [| split; [intros E; apply Ks; rewrite E; reflexivity | exact HkE]].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
      split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
    - (* size = 0: gz_init *)
      rename Ks into Hs0.
      pose proof Hwi2 as (Hsrc2 & Hwa2 & _).
      destruct (Hwa2 HmE1) as (Hfs0 & _ & _ & Hmsg0 & _).
      destruct (proj1 Hfs0 Hs0) as (HainZ & HzZ).
      assert (Hout0 : g_direct gE1 <> 0 -> b_ptr (g_out gE1) = None) by (intros D; exact (proj1 (proj2 Hfs0 D))).
      (* mv a0,s0; jal gz_init *)
      zstep. zstep. ileave.
      replace (g_size gE1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs0).
      eapply implM_post_evt_c3.
      { pose proof (Hinit gE1 file Hs0 HmE1 HainZ HzZ Hout0 Hmsg0) as HI. unfold gz_contract, call_contract in HI.
        cbn [gzio_pc] in HI.
        eapply HI.
        - exact Henv2.
        - split; [exact Hf2 | reflexivity].
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hr01 & Efd3 & Emd3 & Eain3 & Exp3 & Esk3 & Eskp3 & Esrc3
                       & _ & Hszw3).
      (* nothing is pending after gz_init: the write invariant; the position used kept *)
      assert (A0 : s_ain (g_strm (fst r)) = 0) by (rewrite Eain3; exact HainZ).
      assert (Hwi3 : wr_c3 (fst r)).
      { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
        intros _. split; [exact Hfs3|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
        split; [destruct (srcin_of_c3 gE1 Hwi2 HmE1) as (off & Eo); exists off; rewrite Esrc3; exact Eo|].
        split; [exact Hmsg3 | split; [exact Hout3| split; [intros Ha; exfalso; exact (Ha A0)| exact Hszw3]]]. }
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hvr2 as (E1 & E2 & E3 & E4). split; [rewrite Emd3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [unfold gz_used in *; rewrite Exp3, Esk3, Eskp3; lia | rewrite Exp3; exact E4]. }
      assert (Hkh3 : keeps_hd g (fst r)).
      { destruct HkE as (K1 & K2 & K3 & K4 & K5). split; [rewrite Emd3; exact K1|]. split; [rewrite Efd3; exact K2|].
        split; [rewrite Esk3; exact K3|]. split; [rewrite Eskp3; exact K4 | rewrite Exp3; exact K5]. }
      replace (ret_pc (Z_to_bv 64 98616)) with (Z_to_bv 64 98616) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st1 st' m m2 m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      destruct Hr01 as [[Er Hsz3]|Er]; rewrite Er in He0; subst e0.
      + (* gz_init gave the buffers: 0x1803c *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (0 =? -1) with false. cbv iota.
        split; [| split; [exact Hsz3 | exact Hkh3]].
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      + (* gz_init failed: 0x1814c *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4. }
  intros [g0 r0] st2 ms2 HJ1. unfold vp_J1 in HJ1. cbn [fst snd] in HJ1. cbv beta iota.
  destruct (r0 =? -1) eqn:E0.
  { (* gz_init's error *)
    rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g0 st2 ms2 Henv Hlo48 Hlo0 Hmw
             HJ1). }
  destruct HJ1 as (HJ1 & Hsz0 & Hkh0). destruct Hkh0 as (Ekm & Ekf & Eks & Eksk & Ekp).
  assert (Hmw0 : g_mode g0 = GZ_WRITE) by (rewrite Ekm; exact Hmw).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_J2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { (* the pending skip: gz_zero *)
    destruct HJ1 as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                     & v5 & v6 & F2 & fc2 & m2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                     & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 g0 eq_refl) as [Hgok2 _].
    pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    pose proof Hfields2 as Hfs2. destruct Hfs2 as (_ & _ & _ & _ & _ & Hfskip & _). subst skip2.
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    (* ld a0,112(s0); beqz a0 *)
    zstep. zstep. brf Kk.
    - (* no skip: 0x18054 *)
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with false by (rewrite Kk; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold vp_J2. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      split.
      + unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
        split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
      + split; [exact Hsz0|]. split; [exact Hmw0|].
        split; [rewrite (gz_used_ok g0 Hgok2), (gz_used_ok g Hgok); lia|]. lia.
    - (* a skip pending: gz_zero(state) *)
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk).
      destruct (proj1 (proj2 Hwi2) Hmw0) as (Hfs1 & Hroom1 & _ & Hmsg1 & Hout1 & _).
      eapply implM_post_evt_c3.
      { pose proof (Hzero g0 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc] in HZ.
        eapply HZ.
        - lia.
        - exact Hmw0.
        - clear HZ. unfold SN_TEXT_MAX in Hrm. rewrite Ekp, Eksk. lia.
        - exact Hfs1.
        - exact Hmsg1.
        - exact Hout1.
        - exact (proj1 Hwi2).
        - exact Hroom1.
        - exact Henv2.
        - split; [split; [exact Hf2 | reflexivity] |].
          rewrite Ekf. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok0).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hwb3 & Hus3 & Hr01 & _ & Hxl3 & Hxp3 & Hsz3 & Hai3
                       & Hok3 & _).
      replace (ret_pc (Z_to_bv 64 98640)) with (Z_to_bv 64 98640) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st2 st' m m2 m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      (* with the buffers there, gz_zero succeeds and leaves nothing pending *)
      pose proof (Hok3 Hsz0) as Er. rewrite Er in He0. rewrite gzw_wz in He0. subst e0.
      assert (Hwi3 : wr_c3 (fst r)).
      { apply (wr_c3_back_c3 g0 (fst r) Hwb3 Hwi2 Hroom1 Hfs3 Hmsg3 Hout3).
        intros _ Ha. exfalso. exact (Ha (Hai3 Er)). }
      destruct (Hxp3 Er) as (Exr & Esr).
      assert (Hgok3 : gz_ok (fst r)) by exact (proj1 (proj2 Hf3 (fst r) eq_refl)).
      assert (Hur : gz_used (fst r) = x_pos (g_x g0) + g_skip g0) by (rewrite (gz_used_ok _ Hgok3), Exr, Esr; lia).
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hwb3 as (Em3 & Efd3 & _). destruct Hvr2 as (E1 & E2 & _ & E4).
        split; [rewrite Em3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [rewrite Hur, (gz_used_ok g Hgok); unfold SN_TEXT_MAX; lia|]. rewrite Exr. lia. }
      (* li a1,-1; beq a0,a1 *)
      zstep. zstep. first [if_lit | brf Kr].
      apply evt_done. unfold vp_J2. rewrite Er. change (0 =? -1) with false. cbv iota.
      split.
      * unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      * split; [rewrite (Hsz3 Hsz0); exact Hsz0|].
        split; [destruct Hwb3 as (Em3 & _); rewrite Em3; exact Hmw0|].
        split; [rewrite Hur, (gz_used_ok g Hgok); lia|].
        rewrite Exr. lia. }
  intros [g1 r1] st3 ms3 HJ2. unfold vp_J2 in HJ2. cbn [fst snd] in HJ2. cbv beta iota.
  destruct (r1 =? -1) eqn:E1.
  { (* gz_zero's error *)
    rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g1 st3 ms3 Henv Hlo48 Hlo0 Hmw
             HJ2). }
  destruct HJ2 as (HJ2 & Hsz1 & Hmd1 & Hus1 & Hps1).
  rewrite gbind_mbind.
  (* the first vacate, inlined (0x18054 .. 0x180c4) *)
  eapply implM_bind with (Q1 := vp_JV ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1).
  { destruct HJ2 as (ra3 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                     & v5 & v6 & F3 & fc3 & m3 & -> & (Eq8 & Eq9 & Eq18) & Hfc3 & Henv3 & Hfr3 & FR3 & Hf3 & Hwi3 & Hvr3
                     & Hab3).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    destruct (proj2 Hf3 g1 eq_refl) as [Hgok3 _].
    pose proof (gz_ok_inlen_w g1 Hgok3 Hsz1 Hmd1) as Hlen3.
    pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
    pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] _].
    destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                       & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
    pose proof (Hpin _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields3 Hmd1 Hsz1) as Hni.
    destruct (Hsrcin g1 Hwi3 Hmd1) as (off & Eoff). rewrite Eoff in Hni.
    pose proof Hfields3 as (Hfi3 & _). destruct (Hfi3 Hsz1) as (pin & Epin & Einp).
    assert (Hrin : 0 < addr pin /\ addr pin + zlen (b_data (g_in g1)) < 2 ^ 63).
    { rewrite Forall_forall in Hrng3.
      assert (Hin : In (addr pin, addr pin + zlen (b_data (g_in g1))) (gz_fp addr dblocks iblocks g1)).
      { unfold gz_fp, gz_allocs, gz_owned, fp_of. right. apply in_map_iff. exists (pin, zlen (b_data (g_in g1))).
        split; [reflexivity|]. apply in_or_app. left. rewrite (proj2 (Z.eqb_neq _ _) Hsz1). apply in_or_app. left.
        unfold buf_allocs. rewrite Epin. left. reflexivity. }
      pose proof (Hrng3 _ Hin) as R. cbn [fst snd] in R. exact R. }
    assert (Eio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
    assert (Eia : in_addr g1 = addr pin) by (unfold in_addr; rewrite Epin; reflexivity).
    destruct (proj1 (proj2 Hwi3) Hmd1) as (Hfs3 & Hroom3 & _ & Hmsg3 & Hout3 & Hflat3 & Hszw3).
    assert (Ha31 : s_ain (g_strm g1) < 2 ^ 31).
    { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea|Ea]; [lia|].
      specialize (Hroom3 Hsz1 Ea). rewrite Eio in Hroom3. lia. }
    pose proof (keep_intro _ Hfields3) as Kfields3. pose proof (keep_intro _ Hmem3) as Kmem3.
    pose proof (keep_intro _ Hz3) as Kz3. clear Hfields3 Hmem3 Hz3.
    unfold gz_head in Hhead3. unfold zs_head, GZ_OFF_STRM in Hzs3.
    subst inp3.
    unfold implM. apply impl_from_evt.
    (* ld s3,136(s0); li s4,1; beqz s3 *)
    assert (Hni3r : 0 <= ni3 < 2 ^ 64) by (clear - Hni Hrin; lia). zstep. zstep. zstep. brf K0.
    - (* next_in NULL *)
      destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
      { exfalso. subst ni3. kclean K0. lia. }
      subst ni3 off.
      ileave. unfold gz_vacate.
      replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
        by (symmetry; apply Z.leb_le; rewrite Eio, Ea; lia).
      rewrite gret_mret. apply implM_ret.
      eapply evt_mono.
      { apply (vp_tB4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
                 (Z_to_bv 64 0) Hag).
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
        split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
      intros ms' HV. unfold vp_JV. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [left; reflexivity|].
      exists (Z_to_bv 64 0). split; [intros C; exfalso; exact (C Ea) | exact HV].
    - destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
      2:{ exfalso. subst ni3. apply K0. reflexivity. }
      subst ni3.
      (* lwu a0,144(s0); lwu a1,40(s0); ld a2,48(s0); add; add; bgeu a1,a0 *)
      zstep. rewrite zx32_wz_c3 by lia. zstep. rewrite zx32_wz_c3 by lia. zstep. zstep. zstep. zstep. brf K1;
        rewrite ?unsigned_lit_wrap in K1;
        change 18446744073709551615 with (Z.ones 64) in K1; rewrite ?Z.land_ones in K1 by lia;
        repeat (rewrite Z.mod_small in K1 by lia).
      + (* the input ends inside the first half: nothing to do *)
        ileave. unfold gz_vacate.
        replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
          by (symmetry; apply Z.leb_le; rewrite Eio; lia).
        rewrite gret_mret. apply implM_ret.
        eapply evt_mono.
        { apply (vp_tB4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
                   (Z_to_bv 64 (addr pin + off)) Hag).
          unfold vp_at. do 24 eexists. split; [reflexivity|].
          split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
          split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
        intros ms' HV. unfold vp_JV. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [left; reflexivity|].
        exists (Z_to_bv 64 (addr pin + off)). split; [intros _; rewrite Eia, Eio; reflexivity | exact HV].
      + (* the input reaches into the second half: gz_comp(state, Z_NO_FLUSH) *)
        (* mv a0,s0; li a1,0; jal gz_comp *)
        zstep. zstep. zstep. ileave. unfold gz_vacate.
        replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with false
          by (symmetry; apply Z.leb_gt; rewrite Eio; lia).
        rewrite gbind_mbind.
        eapply implM_bind.
        { pose proof (Hcomp g1 file Z_NO_FLUSH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc] in HC.
          eapply HC.
          - unfold Z_NO_FLUSH, Z_BLOCK. lia.
          - exact Hmd1.
          - exact Hfs3.
          - exact Hmsg3.
          - exact Hout3.
          - exact Ha31.
          - exact Henv3.
          - split; [split; [exact Hf3 | reflexivity] |].
            split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
            split; [destruct Hvr3 as (_ & Efd & _); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 Hwok0)|].
            intros bs off' ua Eu _. rewrite Eoff in Eu. discriminate.
          - rewrite Esp. lia.
          - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc3. }
        intros [g4 r4] st5 ms5 Hpost.
        destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & m4 & Ems &
                           Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
        subst ms5. destruct HR4 as (((He0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr014 & Hsz4 & Hxp4 & Hai4
                                    & Hdir4 & Hr04 & Hs04).
        cbn [fst snd] in *.
        replace (ret_pc (Z_to_bv 64 98696)) with (Z_to_bv 64 98696) by (apply bv_eq; vm_compute; reflexivity).
        destruct (vp_call_step c s st3 st5 m m3 m4 sp ra s0 s1 s2 s3 s4 Hfr3 Hfr4 FR3 Hab3 Esp) as (Hfr5 & FR5 & Hab5).
        cbv beta iota. rewrite Hs04. change (0 =? 0) with true. cbv iota. rewrite gret_mret. apply implM_ret.
        pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
        pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 [Hnz4 Hhi4]].
        pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
        destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                           & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
        pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
        pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR5) as KFR5.
        pose proof (keep_intro _ Hab5) as KHab5. pose proof (keep_intro _ Hfr5) as KHfr5.
        pose proof (keep_intro _ Henv4) as KHenv4.
        clear Hfields4 Hmem4 Hz4 FR5 Hab5 Hfr5.
        unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
        (* lwu a2,144(s0); ld s3,48(s0); beqz a2: nothing left, 0x18170 *)
        zstep. rewrite Hs04, (zx32_wz_c3 0) by lia. zstep. zstep. first [if_lit | brf Kz].
        (* sd s3,136(s0): next_in = in *)
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl psegs mm) as WMz end.
        zstep.
        set (g2 := set_src (SrcIn 0) g4).
        unfold keep in Kfields4, Kmem4, Kz4, KFR5, KHab5, KHfr5, KHenv4.
        lazymatch type of MUz with munch _ _ ?mm =>
          assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g4)) g2);
          [ eapply (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                      m4 mm g4 g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                      p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
              [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
              | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
                intros x Hx; cbn in Hx |- *; split; [clear - Hx; lia | exact I]
              | exact WMz
              | rewrite <- Hfile4; unfold gz_head; exact Hhead4
              | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
              | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
                refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
                [ intros C; exfalso; apply C; exact Hs04
                |
                  intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Hs04 Hm) ]
              | exact Hs04
              | .. ]; reflexivity
          | ];
          assert (Hf5 : gzf' st5 mm file (Some g2));
          [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
            intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
          | ];
          destruct (vp_own_step c s st5 m m4 mm (owned dblocks iblocks (Some g4)) sp tp lo [(file + 136, file + 184)]
                      ra s0 s1 s2 s3 s4 KHenv4 KHfr5 KFR5 KHab5 Esp MUz) as (Henv6 & Hfr6 & FR6 & Hab6);
            [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
              rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [clear - Hx; lia | exact I]
            | exact WMz | assumption | ]
        end.
        assert (A0 : s_ain (g_strm g2) = 0) by exact Hs04.
        assert (Hwi5 : wr_c3 g2).
        { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
          intros _. split; [exact Hfr4'|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
          split; [exists 0; reflexivity|].
          split; [exact Hmsg4 | split; [exact Hout4| split; [intros Ha; exfalso; exact (Ha A0)|]]].
          pose proof Hwb4 as (_ & _ & _ & _ & Hsw4). exact (Hsw4 Hszw3). }
        assert (Hvr5 : vp_rel g g2).
        { destruct Hwb4 as (Em4 & Efd4 & _). destruct Hvr3 as (V1 & V2 & V3 & V4).
          split; [change (g_mode g4 = g_mode g); rewrite Em4; exact V1|].
          split; [change (g_fd g4 = g_fd g); rewrite Efd4; exact V2|].
          split; [change (gz_used g4 <= gz_used g + SN_TEXT_MAX); rewrite Hused4; exact V3|].
          change (x_pos (g_x g) <= x_pos (g_x g4)). rewrite Hxp4. exact V4. }
        eapply evt_mono.
        { apply (vp_t174 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g2 st5 _
                   (Z_to_bv 64 inp4) Hag).
          unfold vp_at. do 24 eexists. split; [reflexivity|].
          split; [repeat split|]. split; [exact Hfc4|]. split; [exact Henv6|]. split; [exact Hfr6|].
          split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5| exact Hab6]. }
        intros ms' HV. unfold vp_JV. cbn [fst snd].
        split; [reflexivity|].
        split; [change (g_size g4 = g_size g1); exact (Hsz4 Hsz1)|].
        split; [change (g_mode g4 = g_mode g1); destruct Hwb4 as (Em4 & _); exact Em4|].
        split; [exact Hused4|]. split; [exact Hxp4|].
        split; [right; split; [exact Hs04 | reflexivity]|].
        exists (Z_to_bv 64 inp4). split; [intros C; exfalso; exact (C Hs04) | exact HV]. }
  intros [gv vr] st4 ms4 HV.
  destruct HV as (Evr & Eszv & Emdv & Eusv & Expv & Hgv1 & R19 & HR19 & HV). cbn [fst snd] in *. subst vr.
  cbv beta iota.
  rewrite andb_false_r. cbn [andb].
  unfold vp_V1 in HV.
  assert (Hgokv : gz_ok gv) by (destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)); eapply vp_at_gzok; exact HV).
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eea.
  { (* a set error with no retry: return it *)
    rewrite gret_mret. apply implM_ret.
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HErrv & _).
    unfold in_int in HErrv.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact Hmw | lia | exact HV]. }
  (* 0x180c8: lwu a0,144(s0); bnez a0 *)
  assert (Hszv : g_size gv <> 0) by (rewrite Eszv; exact Hsz1).
  assert (Hmdv : g_mode gv = GZ_WRITE) by (rewrite Emdv; exact Hmd1).
  assert (Hszb : g_size gv <= 32256).
  { pose proof HV as HV0. destruct HV0 as (ra4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hwi4 & _).
    destruct (Hszw gv Hwi4 Hmdv) as [E|E]; [exfalso; exact (Hszv E)|].
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & HW & _). lia. }
  destruct HV as (ra4 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & w3 & w4 & w5
                  & w6 & F4 & fc4 & m4 & -> & (Eq8 & Eq9 & Eq18 & Eq19) & Hfc4 & Henv4 & Hfr4 & FR4 & Hf4 & Hwi4 & Hvr4
                  & Hab4).
  subst q8 q9 q18 q19.
  pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
  pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 gv eq_refl) as [Hgok4 [Hnz4 Hhi4]].
  pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
  destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4 & ao4
                     & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
  pose proof Hfields4 as Hfd4. destruct Hfd4 as (Hfin4 & _ & _ & _ & _ & _ & Hfni4 & _).
  destruct (Hfin4 Hszv) as (pin4 & Epin4 & Einp4).
  pose proof Hwi4 as (Hsrc4 & Hwa4 & Hflat4).
  assert (Eia4 : in_addr gv = inp4) by (unfold in_addr; rewrite Epin4; symmetry; exact Einp4).
  pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
  pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR4) as KFR4. pose proof (keep_intro _ Hab4) as KHab4.
  pose proof (keep_intro _ Hzs4) as KZs4.
  clear Hfields4 Hmem4 Hz4 FR4 Hab4.
  unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
  assert (Husv : gz_used gv <= gz_used g) by (rewrite Eusv; exact Hus1).
  assert (Hpsv : x_pos (g_x gv) + SN_TEXT_MAX <= POS_MAX) by (rewrite Expv; exact Hps1).
  unfold implM. apply impl_from_evt.
  zstep. rewrite zx32_wz_c3 by lia. zstep. brf Ka.
  - (* input pending: next = next_in + avail_in, from [in]'s start (flat) *)
    assert (Ka' : s_ain (g_strm gv) <> 0) by (intros E; apply Ka; rewrite E; reflexivity).
    destruct (Hsrc4 Ka') as [off Eoff].
    assert (Eo0 : in_off gv = 0) by exact (Hflat4 Hmdv Ka').
    assert (Ezo : off = 0) by (unfold in_off in Eo0; rewrite Eoff in Eo0; exact Eo0). subst off.
    specialize (Hfni4 Ka'). rewrite Eoff in Hfni4.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ka').
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM psegs (vp_body14 fmt args gv) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt, KFR4, KHab4, KZs4.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ gv st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split; rewrite (HR19 Ka'); reflexivity|].
      split; [exact Hfc4|]. split; [exact Henv4|]. split; [exact Hfr4|]. split; [exact KFR4|]. split; [exact Hf4|].
      split; [exact Hwi4|]. split; [exact Hvr4|]. exact KHab4.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + exact Eoff.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS]. pose proof (rw_cells_hd_c3 _ _ _ _ KZs4) as Hz1'.
      replace (in_addr gv + in_off gv) with ni4; [exact Hz1'|].
      rewrite Eia4, Eo0, Hfni4. lia.
    + exact Hwok0.
  - (* nothing pending: ld s3,48(s0); sd s3,136(s0): next_in = in *)
    assert (Ka' : s_ain (g_strm gv) = 0) by (first [exact Ka | kclean Ka; lia]).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl psegs mm) as WMz end.
    zstep. zstep.
    set (g2 := set_src (SrcIn 0) gv).
    unfold keep in Kfields4, Kmem4, Kz4, KFR4, KHab4, KZs4.
    lazymatch type of MUz with munch _ _ ?mm =>
      assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self gv)) g2);
      [ eapply (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                  m4 mm gv g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                  p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
          [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
          | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
            intros x Hx; cbn in Hx |- *; split; [clear - Hx; lia | exact I]
          | exact WMz
          | rewrite <- Hfile4; unfold gz_head; exact Hhead4
          | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
          | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
            refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
            [ intros C; exfalso; apply C; exact Ka'
            |
              intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Ka' Hm) ]
          | exact Ka'
          | .. ]; reflexivity
      | ];
      assert (Hf5 : gzf' st4 mm file (Some g2));
      [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
        intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
      | ];
      destruct (vp_own_step c s st4 m m4 mm (owned dblocks iblocks (Some gv)) sp tp lo [(file + 136, file + 184)]
                  ra s0 s1 s2 s3 s4 Henv4 Hfr4 KFR4 KHab4 Esp MUz) as (Henv5 & Hfr5 & FR5 & Hab5);
        [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
          rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [clear - Hx; lia | exact I]
        | exact WMz | assumption | ]
    end.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with true by (rewrite Ka'; reflexivity).
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM psegs (vp_body14 fmt args g2) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ g2 st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split; unfold in_addr, in_off; cbn; rewrite Epin4, Einp4; f_equal; lia|].
      split; [exact Hfc4|]. split; [exact Henv5|]. split; [exact Hfr5|]. split; [exact FR5|]. split; [exact Hf5|].
      split; [| split; [exact Hvr4 | exact Hab5]].
      apply (wr_c3_in0_c3 gv g2 Hwi4 Hszv); try reflexivity.
      change (s_ain (g_strm g2)) with (s_ain (g_strm gv)). change (g_size g2) with (g_size gv). rewrite Ka'. lia.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + reflexivity.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS].
      lazymatch goal with Hz' : rw_cells _ ?mm (file + 136) (C8 (Z_to_bv 64 inp4) :: _) |- rw_cells _ ?mm _ _ =>
        pose proof (rw_cells_hd_c3 _ _ _ _ Hz') as Hz1' end.
      replace (in_addr g2 + in_off g2) with inp4; [exact Hz1'|].
      unfold in_addr, in_off. cbn. rewrite Epin4. cbn. lia.
    + exact Hwok0.
Qed.

(** gzvprintf's statement at zlib 1.4, given that a handle's [again] word is a C int (gz_ok's 26th conjunct) and the next_in pin of write handles (gz_fields' last conjunct); each premise
    closes by its conjunct. *)
Theorem gzvprintf_ok_if :
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  (forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
     gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g) ->
  gzvprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  intros Hag Hpin Hsrcin Hszw.
  unfold gzvprintf_stmt, gz_contract, call_contract. intros f file Fm VA fmt args slots out Hgv Hsh Hlen Hroom Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv (Hat & Hfmt & Ha1 & Ha2 & Hva & Hwok) Hlo Hsp Hfc.
  subst a1 a2. unfold gzio_pc.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hat as [Hf Ha0]. subst a0.
  pose proof (Hstk_nn FGz_init) as Hsn_i.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  pose proof Hst as (Hlo0 & _ & _).
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Hva) as Kva. clear Hva.
  pose proof (keep_intro _ Hfmt) as Kfmt. clear Hfmt.
  pose proof (keep_intro _ Henv) as KHenv.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* the frame: add sp,-48; sd ra, s0..s4 *)
  carve_frame 48%nat Hst.
  apply (rw_cells_split_CB psegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  unfold implM. apply impl_from_evt.
  do 7 zstep.
  unfold keep in KHenv.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Henv1 : env c s mm (owned dblocks iblocks f) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo);
    [ eapply (Lpush c s m mm _ sp _ tp lo KHenv);
      [ rewrite Esp; lia
      | eapply munch_weaken; [| exact MU]; intros x Hx; destruct Hx as [Hx1 _]; split; [exact Hx1 | exact I]
      | exact WM | assumption ]
    | ];
    assert (Hfr1 : frame c s s m mm sp [])
      by (eapply (Lloc c s m mm sp [] lo); [exact MU | exact WM | do 3 eexists; split; [eassumption| lia]]);
    assert (Hab1 : forall x : word, bv_unsigned sp <= bv_unsigned x -> mm x = m x)
      by (intros x Hx; apply MU; cbn; split; [lia | exact I])
  end.
  unfold keep in Kf.
  destruct f as [g|].
  2:{ (* NULL: -2 *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    ileave. unfold gzvprintf. rewrite gret_mret. apply implM_ret.
    zstep. zstep. zstep. first [if_lit | br K].
    unfold vp_Q. eapply vp_epi0; [exact KHenv | exact Hlo48 | exact Hlo0 |].
    do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|].
    apply (vp_res_same None _ _ _ _ _ Hapi); [unfold Z_STREAM_ERROR; lia |].
    split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity] | exact I]. }
  (* a handle *)
  destruct (proj2 Kf g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof (Hag g Hgok) as Hag0. unfold in_int in Hag0.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (Hf1 : gzf' s mm file (Some g)) end.
  { eapply (gzf_frame_c3 addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame);
      [exact Kf | exact Hapi | exact MU | exact WM | apply stack_disj_c3; exact Hssep]. }
  clear MU WM.
  pose proof (wr_c3_of_api g Hapi) as Hwi.
  assert (Hvr0 : vp_rel g g).
  { split; [reflexivity|]. split; [reflexivity|]. split; [unfold SN_TEXT_MAX; lia | lia]. }
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  clear Hzs Hfields Hmem Hz.
  apply head_again_c4 in Hhead.
  (* mv s0,a0; li a0,-2; beqz s0 *)
  zstep. zstep. zstep. br K0.
  (* mode: lw a3,24(s0); lui; addw; bne *)
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K1.
  { (* not writing: -2 *)
    ileave. unfold gzvprintf. replace (not_writing g) with true.
    2:{ symmetry. unfold not_writing. apply orb_true_intro. left. apply negb_true_iff. apply Z.eqb_neq.
        unfold GZ_WRITE. intros E. apply K1. rewrite E. reflexivity. }
    rewrite gret_mret. apply implM_ret.
    eapply vp_epi_same; [exact KHenv | exact Hlo48 | exact Hlo0 | exact Hapi | unfold Z_STREAM_ERROR; lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
    split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1]. }
  assert (Hmw : g_mode g = GZ_WRITE).
  { change 18446744073709551615 with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia.
    unfold GZ_WRITE. apply (mod64_int_eq_l _ _ K1); lia. }
  clear K1.
  (* err: lw a3,120(s0); beqz a3 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* no error: 0x1800c *)
    assert (Hew : g_err g = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    clear K3.
    ileave. unfold keep in Kfmt, Kva.
    eapply (vp_main g file Fm VA fmt args slots out); [exact Hag | exact Hpin | exact Hsrcin | exact Hszw | exact Hgv | exact Hsh
           | exact Hlen | exact Hroom | exact Hapi | exact Hmw | unfold not_writing; rewrite Hmw, Hew; reflexivity
           | exact KHenv | exact Kfmt | exact Kva | exact Hwok | exact Hlo | exact Hsp |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; reflexivity]|].
    split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
  - (* an error: again, lw a3,76(s0); beqz a3 *)
    zstep. rewrite sx32_wz by lia. zstep. brf K4.
    + (* not retryable: -2 *)
      ileave. unfold gzvprintf. replace (not_writing g) with true.
      2:{ symmetry. unfold not_writing. apply orb_true_intro. right. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. unfold Z_OK. intros E. apply K3. rewrite E. reflexivity.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K4. rewrite Z.land_ones in K4 by lia.
            apply (mod64_int_eq_l _ _ K4); lia. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi_same; [exact KHenv | exact Hlo48 | exact Hlo0 | exact Hapi | unfold Z_STREAM_ERROR; lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
      split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
    + (* retryable (EAGAIN): 0x1800c *)
      assert (Hnw : not_writing g = false).
      { unfold not_writing. rewrite Hmw.
        replace (g_err g =? Z_OK) with false
          by (symmetry; apply Z.eqb_neq; unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
        replace (g_again g =? 0) with false
          by (symmetry; apply Z.eqb_neq; intros E; apply K4; rewrite E; reflexivity).
        reflexivity. }
      ileave. unfold keep in Kfmt, Kva.
      eapply (vp_main g file Fm VA fmt args slots out); [exact Hag | exact Hpin | exact Hsrcin | exact Hszw | exact Hgv | exact Hsh
             | exact Hlen | exact Hroom | exact Hapi | exact Hmw | exact Hnw
             | exact KHenv | exact Kfmt | exact Kva | exact Hwok | exact Hlo | exact Hsp |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [split; [reflexivity | split; reflexivity]|].
      split; [exact Hfc|]. split; [exact Henv1|]. split; [exact Hfr1|].
      split; [exact FR|]. split; [exact Hf1|]. split; [exact Hwi|]. split; [exact Hvr0| exact Hab1].
Qed.

(** gzvprintf's statement at zlib 1.4 (GzRel: the next_in pin with its size-0 half; GzContracts with the handle's size clause): the four premises of [gzvprintf_ok_if] are conjuncts of gz_ok, gz_fields and
    wr_api. *)
Theorem gzvprintf_ok :
  gzvprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof. exact (gzvprintf_ok_if again_of_ok_c3 ni_pin_of_fields_c3 srcin_of_c3 szw_of_c3). Qed.

End V.
