(*                      (G11,           ): the 4 "block outside the image" bounds (RAh / RBh, from rblock_range) were 11-15 numerals in DECIMAL; now AddrU.img_lo / AddrU.img_hi, the terms r2's RMalloc_iface.rblock_range uses. *)
(** * DU/Zi/ZiCopyWalkUProof: the proof of layer 1, [copy_walkU] (pc-inflate): [copy_walkU_proof] from the three raw hook steps (HookRawU), [copy_walkU_ok] from malloc's and free's contracts.
    r2 (10-30, gap G2; mmap-port's P r2 carried over by a 3-way merge,                    ): the walk is proved as
    [copy_walkU23] (a window's wbits up to 23, plus the copy's grant ids and its form on Z_OK), and [copy_walkU] is
    derived from it; the tail is ZiCopyTailU.copy_tail23. REPLACE. *)
(*        (seat of             , on loan to             ),             AN EDITION FOR THE ORIGINAL zlib 1.4 inflateCopy
   (driver patch 02 dropped), over       's ZiCopyWalkULem 0b199d7a and ZiCopyTailU e2b4e53a.              text at
            (            's tree tv1). UNREAD. The differences, each marked "       (n)" below:
   (1) PROVISIONAL, TO BE CONFIRMED BY       's STATEMENT: [copy_walkU23] has ONE new premise, after `0 <= dc < 2^64`:
       `(in_codes S lc <-> in_codes S dc)`. The issued code rebases distcode under LENCODE's range test
       (ZiCopyU.rebase_issued_dist); under this premise that is patch 02's `rebase S NS dc` (ZiCopyU.issued_eq_02), and
       ZiCopyTailU.copy_tail23's no-trap premise holds. The post of [copy_walkU23] is unchanged. Layer 1 is in bytes
       (lc, dc are raw cell values), so the fact is a premise here; its model-side form is ZiCopyL2U's to give.
   (2) [copy_walkU_proof] and [copy_walkU_ok] are NOT in this edition: ZiCopyWalkU.copy_walkU (        , not mine) has no
       premise linking lc and dc, so it does not follow from [copy_walkU23] any more. Nothing in tv1 uses the two.
   (3) the `intros` line names the premise (LD); it is kept hidden (LDh) as the text's disjunctions are.
   (4) at each of the two calls of copy_tail23: one more side goal, its premise NT, from LDh.
   (5) after each call: one rewrite by ZiCopyU.issued_eq_02 in the copy's cells. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require F_memcpy F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiCopyWalkUProof () := KReplay.lz_vm "#$neI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6PState!s,&00I47Corelib4Init9Datatypes4list00C!t7V6Malloc<!s,%Blocks5blockI45stdpp9bitvector;definitions2bv00K!t_+7Numbers7BinNums1N02!sD=8positive!sKI3!uo<6option00!w&W7Dsl!w,$D!w,%ds!w,%!ve^8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!yJ/!wi4Z00C:!zYVD17b2DU=R!uj%_iface5RHEAPC!wM^5VmRep>!sz$inj_cells!to_5DUImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXT!vOW3Lib4Step8rw!vDe:!x5&Rep6RERRNOK!#3m@2I!u&Z5Cells4cell00K!skf2!txB1!v6_;!v6&Tree8rauxv_ok!wu[5Frame5munch!#7l<prod!#6S-!sF81!tRbwmonoC46Stdlib5Lists4List2InC5!s=&6ZArith6BinInt1Z2le!#9Sj8blk_addr!t;<3add!t<psize!vT[8RunConst4ATOP!yg_>!#6-/PGRHEAP_block_range_proof!#79l<r!t'-!z425Logic3and00!xd>t!#=x=Z01!s{82eq!sz>6modulo!s~@2!s~9or!#?X>!#>m+1!#3bf4C!#A5?7Z_to_bvC!#?^d9d_sched32!ssi!xp%n!u{g!#3rW!#F9%relim7zlength!{;W6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!{w:x!#I2=3nat00C!#F`;!v_&!sF13Nat3subK!s|@2!sEA!|6h5!u0<3app!sC,!#9_$7ListDef3mapK!#4@;1!#6emA!#6e$fram!#6_%K!tb:6Forall02!#7$l@rclient_write_okK!#5/:2!ve=fst!sC=snd!#D'i5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSPK!}e;1!#AW'9micromega;ZifyClasses7rew_iff!#;,<of_nat!#@r<max!sC=sub!tOB5mkrelC!u677iff_sym!t,34Znat5Nat2Z7inj_iff!uv:q!uvD6mkapp2!t1+5!t0$8PeanoNa!#4M'!tQ>;inj_sub_!v#6!sM-9is_nonneg!vL<8max_spec!u&69SatDivModCZ_mod!sr&!syC7div_mod!v~83no!xF?ul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!ue$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!x{84True!#K:\9LiaTuning9zify_doneI!wm5:ZM!y|,!uf$!t2$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#Ox<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp23K!urA1!sF<!#a1&2!utF5!wG<8B!sJ&C!zT@CZ!sT$Checker_sou!w|?bool!#Tv>!sF$1!t@A=!t@0C!zl<4find!#@aB!#V2aB!#\V&_transportK!u3@!}{0!yCE5Psatz06!sOK2!tLN!|'G6!zfE1!{XI5!t<F!#S<8!#6g$0C!#Ha_:!wl%!#X>^!x`%=disjoint_fromC;!#BU\2Zi>ZiCopyWalkULemD!yd5_n!#`8j>!#`8&!#Ih$I!|#B0!#g>eRAUXV_CELLC4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!tGV8ZlibSpec6zmodel<InflateState=i!s3%_!#o+&!w{^3Tr27LibRepP7lbl_rel!#S&e8d!#^,$s!z[[3Mem7mem_inv!#Z>@;bv_unsigne!#B&<3pow!#L_kATP!uM[2FP4frm0!w%_7Arm!w1$ids_ok!#Qzl=!#Qz&range!~ib;!~i-8no_hookX!szb7!sz%U8codes_lo!svj9CODE_SIZE!swj6ENOUGH!#PB<to_nat!w%n7no_lib!#T8W!#3s?7is_mode!t#t8is_wbits!t$yhav!u&h4Prog3blk!tut=is_window_blk!#Q78iff!#=%p4hide!}=kin_!}@$!#lQ?3!#@-`3stk!t~b8HookRawU9hook_preR!#h#j<al!$$R%bit!#I}A2I!#>s9?!s<2>Riscv!sE+=machin!#>,+!vnZ4Exec3evt!sg[6M!uj$2MS!xAbmkR!tRb6ret_pc!sl[8PropExec7seg_rom!#<~_ZHooksD6req_fa!$7j[5Stdio9stdout_!$7LZ!$8]-5ps_so!|Lk7dd_tic!}DaSp7USpPres5rpresC<!ss]3Tr22Sp5HookU6!~:$X!#<Am3cc!suo8is!$19%!#?Jirebas!#C,oz!tp'!|e[!$%x&7ATOP!#B~d!#:Z1E!#Ev/_statics!#BC;>pow_po!#g|C:pow!sJ&!#U&E7!#UuH!#_AE5!#Ut75False!$<|?N00K!#Q6G4tree02!sSO!#_lD1!#A?f6ZIface4Z_OK!#P}e:s!$%C'!stf9s!#Qt'!yJ;4to_N!#D@sDSIZEOF_!#U6/!#@9eBytes3m32!uF=of_N!#i]'!$89,5NoDup!$1\=3opp!s_+7Sorting;Permutation!s2/0!#RW`LibInvD8inf_blks!#Havet_sel!t-$!{On3arr!t|t;!t|$!#Ja$!t't?!t'-!v'r7arr_len!u&t9!#Mh'!t|sget!#_Lj4bmap!xzw!zv,!#d9:firstn!#='pBapart_of_pointwise!$-y;1!#l<M3!#m9J4!#<X=3Pol!#l?E!sp&5!sOK7!#>fE3!#U#78eq_ind_r!wKq<!#;E'_sd!t%q9m32_small!#@`D7!uj86!uj%!$+%73Z2N2idK!#9p<2!sB>!$8L_!#d&0:!$8K$perm!#F3y!$8#&_cons!t2qA!#G?0wokC!#=$>B!s2-_middle!xJE6!#O]i;rpre!#ro%!syj>!sy%of_munch!s|j<!s|%weaken!v>E4!#NGm7ZS!#h\f!y<2?!vE1'!|Km<!z>'add!#50q@fresh_!#9[$!t,$!#\i_7outs!#d0d@!ts-!sd$>perm!#<o$non!t,tB!#Bk-none14!#6M+N!#H_'Nat1N3eqb!sC<8eqb_ref!$>N9and_in!$:k89False_ind".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                          speed (                step 1; proof only) *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
(*                                  speed (proof only; for          's G11): [dlia] = lia first WITHOUT the context's
   disjunctions, iffs and (non-negation) implications, the case splits that made this file's lias slow (the fresh_apart
   facts FA* / FB* pile up); lia itself is the fallback, so every goal lia proved is still proved. No Section hypothesis
   of this file is a disjunction, an iff or a non-dependent implication *)
Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].
(*                          speed: [dliak] = dlia with one more try before the plain-lia fallback: lia with exactly ONE of
   the context's disjunctions kept, each in turn (the copy-tail and auxv side goals each read one placement disjunction;
   with all of them visible lia split 2^5 cases) *)
Local Ltac dliak := first [ solve [ clear_disj; lia ]
                          | match goal with K : _ \/ _ |- _ => solve [ revert K; clear_disj; intros K; lia ] end
                          | lia ].

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a conditional branch the stepper left open: refute the taken / fallthrough side by lia *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem ZiCopyTailU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require HookRawUProof.

(* zlib 1.4 (                 ): the STATEMENT below is at the 1.4 row and layout (as ZiCopyWalkU.copy_walkU: 13-argument
   is_cells, whave, Api14.inflateCopy14_m, the failure store into dest), and its second fact is now: the copy is the
   source with its two block ids set AND a window array that is the source's on [0, whave). *)
(** r2 (10-30, gap G2): [copy_walkU23] is [copy_walkU] with (1) a window's wbits up to 23, as srep_inf allows, and (2) two
    facts about the copy on Z_OK, from the pure run of inflateCopy_m: the grants are the copy's blocks, and the copy is
    the source with its two block ids set. [copy_walkU] follows from it (copy_walkU_proof below). *)
Section W23.
  Context {rc : runConstT}.
  Definition copy_walkU23 : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (src dst S win : Z) (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte)
           (opq mode wbits whave lc dc nx : Z),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegs m src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1) ->
      0 < src -> src + ZS_SIZE <= 2^47 -> src mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) src ZS_SIZE -> no_hookX src ZS_SIZE ->
      rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE -> no_hookX S IST_SIZE ->
      0 <= mode < 2^31 -> 0 <= wbits < 2^32 -> codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH ->
      0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (*                   (1), PROVISIONAL: the ORIGINAL inflateCopy rebases distcode under LENCODE's range test *)
      (in_codes S lc <-> in_codes S dc) ->
      0 <= win ->
      (win <> 0 -> 0 <= wbits <= 23 /\ win + 2^wbits <= 2^47 /\ rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb]
                   /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2^wbits) /\ no_hookX win (2^wbits)
                   /\ 0 <= whave <= 2^wbits) ->
      rw_cells psegs m dst [CB 112 dj] -> 0 < dst -> dst + ZS_SIZE <= 2^47 -> dst mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) dst ZS_SIZE -> no_libX dst ZS_SIZE -> dst + ZS_SIZE <= ab ->
      (dst + ZS_SIZE <= src \/ src + ZS_SIZE <= dst) -> (dst + ZS_SIZE <= S \/ S + IST_SIZE <= dst) ->
      (win <> 0 -> dst + ZS_SIZE <= win \/ win + 2^wbits <= dst) ->
      is_mode s = mode -> is_wbits s = wbits -> is_whave s = whave -> (win = 0 <-> is_window_blk s = None) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk s) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                          (* zlib 1.4: a failure stores dest->state = NULL *)
                          /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                          /\ exists dj', rw_cells psegs m' dst [CB 112 dj']
                | Some s' =>
                    rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                    /\ Permutation.Permutation (map fst nb) (LibInvD.inf_blks s')
                    (* zlib 1.4: the copy's window array is the source's on [0, whave) only (SEQ's window clause) *)
                    /\ (exists (b : N) (ow : option N) (A : arr),
                          s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A
                          /\ arr_len A = match ow with Some _ => 2^wbits | None => arr_len (is_window s) end
                          /\ (forall i, 0 <= i < whave -> arr_get A i = arr_get (is_window s) i))
                    /\ exists (blkS : block) (NS W' : Z),
                         bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR
                         /\ In blkS NL /\ NS + IST_SIZE <= blk_addr blkS + blk_size blkS
                         /\ match is_window_blk s' with
                            | Some bw => exists blkW, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW
                                                      /\ W' = blk_addr blkW + HOOK_HDR
                                                      /\ In blkW NL /\ W' + 2^wbits <= blk_addr blkW + blk_size blkW
                            | None => W' = 0
                            end
                         /\ (W' = 0 <-> win = 0)
                         /\ (dst + ZS_SIZE <= NS \/ NS + IST_SIZE <= dst)
                         /\ (W' <> 0 -> (dst + ZS_SIZE <= W' \/ W' + 2^wbits <= dst) /\ (NS + IST_SIZE <= W' \/ W' + 2^wbits <= NS))
                         /\ rw_cells psegs m' NS
                              (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4
                                 (NS + (nx - S)) b5)
                         /\ rw_cells psegs m' dst (zs_cells z0 NS AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1)
                         /\ (W' <> 0 -> exists wb', rw_cells psegs m' W' [CB (Z.to_nat (2^wbits)) wb']
                                                    /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb)
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_inflateCopy) fc None m (seg_rom psegs)).
End W23.

(** zlib 1.4 inflateCopy's mode test (                 ; `lui a4,        ; add a4,a4,204 ; addw a2,a2,a4 ; li a4,32 ;
    bgeu a2,a4` at + 0x58): mode - 16180 below 32, unsigned *)
Lemma swrap_mode80 : forall mode, 0 <= mode < 2^31 -> bv_swrap 32 (mode + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  ZBridge.mlia.
Qed.
Lemma mode_ltu80 : forall mode, 0 <= mode < 2^31 ->
  bv_ltu (Z_to_bv 64 (mode - 16180)) (Z_to_bv 64 32) = ((16180 <=? mode) && (mode <=? 16211)).
Proof.
  intros mode H. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64).
  destruct (Z.leb_spec 16180 mode), (Z.leb_spec mode 16211); cbn [andb]; apply Z.ltb_lt || apply Z.ltb_ge; ZBridge.mlia.
Qed.

(** setting the self id of a state with no window is setting both ids *)
Lemma iset_window_none : forall s b, is_window_blk s = None -> iset_self_blk s b = iset_window_blk (iset_self_blk s b) None.
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

(** zlib 1.4: ... with its own window array kept (the form of copy_walkU23's second fact) *)
Lemma iset_window_none14 : forall s b, is_window_blk s = None ->
  iset_self_blk s b = iset_window (iset_window_blk (iset_self_blk s b) None) (is_window s).
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

(** ... and its blocks are the one grant *)
Lemma perm_self_none : forall s b (x : bptr * Z), is_window_blk s = None ->
  Permutation.Permutation (map fst [(b, x)]) (LibInvD.inf_blks (iset_self_blk s b)).
Proof. intros [] b x H. cbn in H |- *. subst. apply Permutation.Permutation_refl. Qed.

Section P.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : zalloc_hook_granted.
  Hypothesis ZFR : zfree_hook_raw.

  (** zlib 1.4 (                 ): every failure exit with dest <> NULL ends here: + 0x10c `sd s0,56(a0)` with
      s0 = 0 (dest->state = NULL), `j + 0x118`, `mv a0,a1`, the epilogue, ret. dest keeps 112 writable bytes. *)
  Lemma copy_fail_tail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (SP lo dst rc : Z)
      (dj : list byte) (x1 x8 x9 x18 x19 x20 : word)
      (y1 gp tp t0 t1 t2 y9 a2 a3 a4 a5 a6 a7 y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    stk psegs m lo (SP + -48) -> mem_inv psegs m -> lo + 48 <= SP -> SP <= 2^47 ->
    rw_cells psegs m (SP + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegs m dst [CB 112 dj] -> 0 < dst -> dst + 112 <= 2^47 -> (dst + 112 <= SP - 48 \/ SP <= dst) ->
    (forall (m' : mem) (dj' : list byte),
       munch [(dst + 56, dst + 64)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo SP ->
       rw_cells psegs m' dst [CB 112 dj'] ->
       Q (MS (mkR x1 (Z_to_bv 64 SP) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 rc) (Z_to_bv 64 rc) a2 a3 a4 a5 a6 a7
                 x18 x19 x20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -48)) gp tp t0 t1 t2 (Z_to_bv 64 0) y9 (Z_to_bv 64 dst) (Z_to_bv 64 rc)
               a2 a3 a4 a5 a6 a7 y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x10c))) fc None m (seg_rom psegs)).
  Proof.
    intros until t6. intros ST MI LO SPH FR DST D0 DH DA K.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (LD : length dj = 112%nat) by (pose proof (rw_cells_wf _ _ _ DST) as WF; cbn in WF; tauto).
    rewrite <- LD in DST.
    destruct (H_uwrunU.cb_split3 m dst dj 56 8 DST ltac:(dlia)) as (D1 & D2 & D3).
    change (Z.of_nat 56) with 56 in D2, D3. change (Z.of_nat 8) with 8 in D3.
    replace (dst + 56 + 8) with (dst + 64) in D3 by dlia.
    pose proof (munch_refl [(dst + 56, dst + 64)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* sd s0,56(a0) ; j ; mv a0,a1 ; six loads ; add sp ; ret *)
    zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST SP. zstep. zstep.
    apply evt_done.
    match goal with
    | A : rw_cells psegs ?mm dst ?c1, B : rw_cells psegs ?mm (dst + 56) ?c2, C : rw_cells psegs ?mm (dst + 64) ?c3 |- _ =>
        assert (GL : rw_cells psegs mm dst (c1 ++ c2 ++ c3))
          by (apply (proj2 (rw_cells_app psegs _ _ _ _)); split; [exact A|];
              apply (proj2 (rw_cells_app psegs _ _ _ _)); cbn [cells_size csize]; rewrite ?Nat.add_0_r;
              change (Z.of_nat 56) with 56; change (Z.of_nat 8) with 8;
              replace (dst + 56 + 8) with (dst + 64) by dlia; split; [exact B| exact C]);
        eapply (K mm (cells_bytes (c1 ++ c2 ++ c3))); [exact MU| exact WM| assumption| exact ST|];
        eapply H_updwinU.rw_cells_reshape; [exact GL| cbn [cells_bytes cbytes app]; rewrite ?app_nil_r; reflexivity| |]
    end.
    - cbn [cells_size csize app Nat.add]. rewrite LD. reflexivity.
    - cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [| exact I].
      rewrite ?app_nil_r, !length_app, length_firstn, length_skipn, LD. cbn. reflexivity.
  Qed.

  (** zlib 1.4: what a write into dest's 112 bytes keeps: the heap,          's cells, errno, the auxv cell; and it
      is an rpres over ccX dst. (The failure exits store dest->state = NULL after the last hook call.) *)
  Lemma dst_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab SP dst : Z),
    RHEAP st L m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(dst, dst + 112)] m m' -> wmono psegs m m' ->
    rclient_range L SP dst 112 -> ATOP <= SP -> no_libX dst 112 -> 0 < dst -> dst + 112 <= ab ->
    RHEAP st L m' /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
    /\ rpres L SP (ccX dst) m m'.
  Proof.
    intros st L m m' dd errv ab SP dst HP ALLOCINJ ERR AUX MU WM DR AS DX D0 DAB.
    pose proof (rclient_range_statics _ _ _ _ _ _ HP DR ltac:(dlia) AS) as (DE & DA).
    assert (APB : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
      by (apply apart_of_pointwise; [dlia| dlia|]; intros a Ha Hb; apply (DX a Ha); right; left; exact Hb).
    assert (APE : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
      by (apply apart_of_pointwise; [dlia| dlia|]; intros a Ha Hb; apply (DX a Ha); right; right; exact Hb).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT, APB, APE. unfold RERRNO in ERR, DE. unfold RAUXV_CELL in DA.
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof;
              [exact HP| exact MU| exact WM| constructor; [apply (rclient_range_wok L SP); [exact AS| dlia| exact DR]| constructor]]|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
    eapply rpres_of_munch'; [exact MU| exact WM|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I]. intros Hin. apply HX. left. unfold ZS_SIZE. exact Hin.
  Qed.

  (** zlib 1.4: what a write inside a live block keeps (memset over the copy's block, between the two zallocs) *)
  Lemma blk_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab : Z)
      (b : block) (wl wh : Z),
    RHEAP st L m -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(wl, wh)] m m' -> wmono psegs m m' ->
    In b L -> blk_addr b <= wl -> wh <= blk_addr b + blk_size b -> ATOP <= ab ->
    RHEAP st L m' /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiCopyWalkUProof ()) [] "#'flp%1p%2p%3p%4p'2g0000g0019S1!s-$YS11O1g002gS12g003JS13g003hS14Q!s%1g004MS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;g0052Q12Q13Q!sJ%<O1S1=O1pB1000S1>Q1>g005Tg006`S1?g007iS1@g008jS1AO3Q!sn$9mS1BQ11Q1BQ1Bg00:KS1Cp,2rcf9f8f7O4g00;[S1DQ1@Q1Ag00<lS1Eg00>4S1Fg00?AS1Gf8f6O7g00@LS1HQ1Ef9g00ARS1Ig00B`S1Jg00C@S1Kg00DES1Lf6!v:$EJS1MQ1KO1O3!t<$EjS1N!tQ%:f6O3g00G;Q!sf$H?!tw%O2S1Og00H_S1P!s9%f5f4O4Q1MQ1OO1S1QO3f;f:!se$I?Q1Ef<f;!s4$JCS1RQ11f8f>!s7%ZS1Sg00K6S1Tf9O1f8O2Q1Sf8g00LGS1UQ1Tf:!t|$LdS1Vf:O1O2!sJ$g00N5S1W!t~$O1f<O2g00O;!u6%CfBfAf<f9f3!v;$P^!s>$Q1Tf<O1Q1Vf<O1!tR$R5S1Xg00RPS1Yg00RlS1ZQ1Tf=O1O2Q!sB$SJS1[!wm%SdS1\!sE&g00TDS1]Q18O1S1^O2Q1ZO3Q1XQ1SQ1ZQ1V!sl+!s8$U!s_&!s?+S1_Q!u9+!u7$TbS1`!sS$_Q1]Q!zk4!s%19O1!s$,S1a!s3/b!vE$!skF!s%3g00U<S1cQ1cQ!{|%O1S1d!t9/!s$7S1e!vU+!s$'!uo$!{<&EfDfBO4!s9$!{:&Q1EQ1FQ1GfBfAO7!sA$!{%$BQ1IQ1JQ1KQ1Lf@O1Q!zh-Q!zc'Bf?O3!t7%f0Q1Y!w9$Tf?!w9+[!z`$!wu$!sj$!wh8@!wh4!sR$!s?&S1f!wh/Q!wc&fQ!v~+e!sY&!ul2!tJ-A!tJ<A!tJ4!sR$!s?&S1g!tJ7g!tJ2A!tJ,!w6/IfHfF!w6;FfE!w6/F!w60D!w6:FfC!w6/!uX-C!uX<D!uX4!t+$!s?&S1h!uX7h!uX2D!uX2!t''E!t'4E!t'%!s?$S1i!t'7i!t'2E!t''!v[/MfLfJ!v[;JfI!v[/J!v[0H!v[:JfG!v[/!u9'G!u94!sg$VfH!u9%j!u97j!u92H!u90!so'I!so%I!so%k!so7k!so2!sR$!v$1QfPfN!v$;NfM!v$/N!v$0L!v$:NfK!v$2!t}$K!t}%K!tn%!tz5!sK$!sz$VfL!s?%!u20L!u2-!t\$R!ts$JQ1Kg00Uag00VfS1lQ1<Q1]!#50$2!tq/S1m!u^&!se'U!sh$]Q!#>S$nO2S1o!uV+Q1lQ1:g00WLS1pQ1?!v;%fPO4!s~%!sN3XYS1q!sN6!vA+3!tM8^O2S1r!u?+YfS1s!sz+ZkS1tg00\3S1ug00]@S1vg00^RS1w!t:1!y9%!wY0g00_[S1xQ10Q1=O1S1yQ1y!tR$[g00`5S1zg00`TS1{Q1=f0O2S1|g00a4S1}g00aKS1~Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00ajS20O1O1S2!s'$2O1S23O1S24!s<%5O1S26!$ll@!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$mS27Q1{Q1uQ1vQ!%aC-QO4O1S28O2O2O3!%bM%SQ1G!%bB'bIS29Q27g00cNS2:Q1=g00ckS2;Q1BQ1=Q1lQ1<O1S2<Q28O4f0O3O2!%b9-O2i204restpB0120!%k%4UfTfR!%h#:RfQ!%h#-R!%h#/P!%h#9RfO!%h#'I!s`&T!sw$!%fW/UQ!%fD3Q!%f?-S!%f?7Q!%f:-S!%f:@UQ!%f/&Q!%f&&Q1t!wQ6S!%en8Q1xQ!%ea,Q1zQ1|Q1}Q!xA;T!xA%=!xA0V!xA+Q!x<$Q!x7$Q!x2+2<Q2=!x&9!wz4!sw'!vW@T!vWET!vWAV!vW<!uR&!vEaU!vE%>!vE0W!vEF>!vEC!{?/YfXfV!{?;VfU!{?/V!{?0T!{?:VfS!%p@-!s`$X!wSBV!wSEV!wSAY!{+KW!{+jX!we%?!we0Z!weF?!weH!su'!yx;?!u9fY!u9%@!u90[!u9F@!u9A!yv/]f\fZ!yv;ZfY!yv/Z!yv0X!yv:ZfW!yv4\!xlKZ!xlj\!vY%A!vY0^!vYFA!vYC!tWR]!tW%B!tW0_!tWFB!tW?!x0/af`f^!x0;^f]!x0/^!x00\!x0:^f[!x0/!ubL_!ub%C!ub0a!ubFC!ub9!tF-{Q1=f1O2!tM?`!tM%D!tM0b!tMFDO4f1!tM3!w%/efdfb!w%;bfa!w%/b!w%0`!w%:bf_!&-|1!u['3!u[Ab!|/+!uX'e!uXE!sj2c!sj$4f4!uj3g00dGS2E!uo+hfgfeO4S2F!ur9efdO7S2G!uu,e!&82,c!&7o,!s22c!s/-cQ16!#E:$H!#EK2I!#E^4J!v{,c!v{/S2KO4S2L!w%+efbO3S2MO2S2NO2g00db!uL,ffe!so$OQ!&>y'`f_O4S2OQ1QO3S2Pf^fZfYg00f?S2QQ1Og00f`!si%gO2S2RQ!sS$g00h;S2SQ1S!&,A+g00hUS2T!t&%Q2OO3S2UO!&,W$!&/~$!&;RO!vO+!&DH$2VO1S2W!v=3!s$1Q!t?%X!&@/$i2S2X!t]0YQ1e!sG&`Q1SQ2Yg00iOO!&/-$Ug00j\!tu7cQ!&<o32!t:$!ss4khS2Z!sv'Q2Z!st$7O1S2[!sY-!sV,m:S2\!sV,\Q!sN-!s$'S2]Q1xQ11!s%$XQ!&CL$0fh!&8;+Tf0O1Q!wC+!xP+af`O4S2^!{^%SQ!v-,^O3!&23%0O1Q1Vf0!&4t&O2i211bpB0121S2_O2S2`O2Q2SQ2]Q2`g00nJS2aQ11Q2_faQ2E!ta&afg!ta/a!wW+SQ2Y!t<&a!t<%a!t<'S2bfXg00nd!~s05O2S2c!~v?d!#5S$dO2S2eO2S2fO3S2gQ!&DY&oKS2hQ2cO1S2ig00okS2jQ1Zg010HS2k!w`$aO1S2lQ2hQ2eO1S2m!#3o$S2ng010e!t^$B!tg%O1Q2h!t+%O1!s?$zg011J!&<x%2hf!z?$h!vg$3!sZ%f1f0O3g011g!s1$2O3i221y!vz$2i231x!s1$3Q2cQ2ig012JS2o!sv$iO2Q2f!wu'jQ1ZQ2k!sl&2i241m!sa$4i251n!s1$5S2pQ2lQ2mO2g012d!tt%!u;'!&LX$13J!ue$!s%%pg013jQ27!s^$!tG%lO2S2qQ2eQ2m!s:'mO2OBO<f1O4S2rQ!v=$4QS2s!wb9e!wb%tO2S2uO1S2v!y%$Z!tB$uO1O2S2wQ!sd&=f7O2S2xO1S2y!sN-x!sN%zg0156!uu%!tt$h!tB9g!#8v%!s[${O2S2|!#4%&Y!sd${O2!wr'j!s7'S2}Q2{!|+%!zu$2{Q1Z!sO,}Q1Z!#:U$S2~!wL+!tU?h!tU,O2S30!w;%5XQ1TffO!&C-$S31!u^&!s;%!~^&Z!&CK%!s1%\Q1Tfh!sX+2O2!&RD$!&RJ%33g016IQ1Tfg!sK+4g016j!u3&1^!u3$S35O1!s9'!sx&Ug017CQ1^g017`S36!t:/O2Q3!{l$!t8'7g018=!t]18!&Ig&^!vY+!u'+i!sL+9O2Q1YQ39!t#&!sx':g018d!sR1;!sx$^!wE&X!s4'!sx$j!sL+<!v?%3<!sN$!sx,=g019K!sR1>Q35!uo&!uX%kO!&GN,!s`'?g01:1!sE/S3@!s`,!tO%l!s`+!s2$!sd,Ag01:Wg01;3!sN/S3BeS3CQ3B!}1+!s%$Mg01<?S3DO1Q10Q3DO1g01<kS3E!tu$E!yE%=IS3FQ1Bf4O2S3Gf2g01=gS3HQ1BO1O4f1Q!sF%3O2O4S3Ig01>ES3J!sF$g01>cS3Kg01?GS3L!s;'@2S3Mg01@QS3NQ3Ng01A1S3Og01AQS3PQ!sQ&Q3MQ!sG$Q!sB$B5S3Q!tf%B`S3R!u?$!#=-%2S3Sg01CCS3Tg01CjS3U!u?$!sL%5O2S3V!s4'6O2S3W!#BU$1DMS3XO7S3Yg01DmS3ZQ3NO1Q3K!tU7Q!tl9Q!tg$Q3VQ3T!t4'4!th+[O4Q!t2%\Q!t,&g01EOS3]!ss9\Q3YO7O8O8g01F3!sK,OO2S3^g01FUf0f2Q2og01GGS3_g01GgS3`!#39$!s6$HGf0f!|T$`O3dg01I3!tg$Zf1O3O4S3ai264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#M-$:i2;4__x3!s4$;i2<4__x4!s4$<!z91Sf2Q1Uf0!yJ$2Q1Sf1f!&Kz'f2!#HU$Sf4Q1Uf2f5!#=4$!#3y-pB1129!s+$:!s+$;!s+$<f0Q1VfnO1flfmQ1T!s1$cfdO6i2=7__arith!u@$=!#>Z+mO1fl!t@%k!#>X%mO1Q1Vfm!#>X&ei2>2H4!s`$>i2?2H3!s2$?i2@2H2!s2$@i2A2H1!s2$Ai2B2H0!s2$Bi2C1H!s1$Ci2D6__sat6!s6$Di2E2z5!s2$Ei2F2H!s2%Fi2G5cstr!sh%Gi2H4cstr!s4$Hi2I3RL!sA%IQ2beO4O4O3O3g01IRS3bQ1OQ2RO2O6O:Q2EQ2GQ2NQ2E!#JD5!s%1!#Ii53c!#eJ1eQ1UQ3cQ1nO2S3d!#]+3p!#AM0!#]OAd!#]O4S3eO4S3f!tA6^O2S3g!#[;9d!wq$!#K[-3hO4S3i!#V5>2u!#O3,f!#J5E!#ML'4Q!#MH2!vZ5j!#R[Bt!#Vf>S3kO2S3lO2S3!#A}$J3S3nQ1EQ2Pfffe!v2$mfAfZfYQ2rQ2nQ2vQ2wQ2yQ2zQ2|Q2~Q30Q1BQ31Q33Q34Q37Q38Q3:Q3;Q3=Q3>Q3?Q3@Q3AQ!#8r5JQ3Dg01KDS3og01L0S3p!#6}$LYS3qQ1BQ24O2S3rQ!s?$Q!s:&1O2S3s!s4&1~Q20!#5]$t!ze&MBS3uO2!t/%Q3o!sd'!sm22O2S3v!s4'0O2S3wO3O3Q!sc%MQ3D!yJ'x!#:b&Q3IQ!#9s%!#7g9g01MnS3y!#8'U!#9G$SQ3WO3S3zQ3Tg01NRS3{!u_$bO2S3|!#89%!sqB!sX%eO2S3}Q3TQ3S!s^&O7S3~Q!#9z_!t&%ZO2S40g01O5S41!t/,S42!t,a[!t~$z!su+3!suaS!su$V!su+4!su,!#;c9!x%]!v8$3cO2S45!vF'!&[H'3!tW0!u{G45!w{+g01O\!sW7O5S46!#=a$O8O8Q3^Q3a!#<]$!#<Q$!#<H$!#<@$!#<8$!#<0$!#<$6!&^?%!#;j&!&^5'f!#Qw$47!#G2$f3O2S48Q1Sf3Q1Uf4f5O2S49O2S4:Q1Sf5!sH%;!#V1+!#6a%!v''S4<f4!#;[$5!vO$O2g01P@S4=!#<y3!#=,L!#=%&lfmfQf^fcfdO8S4>!#=%,!t[$4<!#=$+!tK%Q4=O2e!#<o$!#<i$!#<c$!#<]$!#<W$!#<R&J!#<R$!vw%Ji2K2z!w1%Ki2L2H!s2%L!#<I$!#<A$!#<:%!v'22h!#4j'1O2f`!t`%_!yV&?!tc'!s]5g01P\S4@Q1mO1O1S4A!se&!s[,g01QeS4BQ2PQ3cQ4AO3e!#=D$3fQ3mQ!#860dQ3ef=!#86{!#6<NQ!#4KD!#3fD!#39D!~d~!s+&!~_,nO2S4CO3S4D!s9&2[O2S4E!~pWD!~p+Q!~Ul47Q48Q4:Q!}g3d!tx&F!}b-d!|=+!}]SQ!}?6F!}?-d!}?Q!}5%!}/%!}%IdQ2hQ26O1S4G!}#0dO2S4H!}#9!s[$4@Q3e!|z%I!|z'!sV,!|u&dQ4I!|u,iQ3l!|u2gQ3hf9!|u~!|u~!|u~!|uj^O2O3S4JQ!|gYJ!|g~!|g4g!|g&K!|g-g!|gpK!|g-g!|g~!|g$gQ!|_2gO2S4L!|_9g!|_'h!|_%M!|_'L!|_3gQ4M!|_&aQ1yQ3kf5Q2EQ2g!#Nx'!#LrDdO4f5!#Lr0S4NO4f1g01S1!}S+jQ4NQ2lQ2qf0!}Y~!}Y~!}Y~!}Y[!#G6$jO2S4O!#;B&l!#G1XO!}V~!}V4j!#m2$4P!}V-j!}VpP!}V-j!}Vv!|Q&!u?$3eO;O4!s$'Q2Ge!|T$LQ2M!#:@02JQ2Kf\!{e~!{e~!{e~!{e`2JO2S4QQ4C!{]WQ!{]~!{]32J!#F'%R!{],2J!{]pR!{],!t$-!#:5x2!#xM$3!#Mt0!wU%S!#::7!sX%4@Q2K!#::$T!#::&S!#::12JQ4TO3eO:g01TT!$+g$ffefbQ2Pf[!|P%QQ1O!s%$!#vn$!$#w%f0O3S4UfcO2S4V!v7'U!#aS0!$/m-4!$/y0!s/'!$+PBO1S4W!#To%UQ4W!#?Y%X!$%r'!tW%Y!#hQ$i2M2iv!yC$MS4Z!$-|$!#a+x!s%%!#`%1!#_j$5O2S4[!s:'sQ3wO3S4\!#_y'!#`^:vQ4\!#`H'S4]!sP&!s/+!sY+!t',vQ!#ae$!#`{3!s;$!#4U'!#t[+Q3Gf2!#t;%6O2!#tI$!s?%!s:$5O2f3Q!#tg'O4!#57C!#3_\WQ!#tK+!#rd%1!#F}$^Q3TQ!#a[J!#aP$W!#3i+!#6'A!st@!tI&!tf$2VO2S4_!tT+!s}_0Q41!ts,!sra_!tq$[!srg!#w0$4^!srhWQ!#ey-!#:0C\!yRY!#y2${!v$$WO2S4`!y=I!#N#$`!#Mo+!#gr+!#:0+!#:4Vi2N4__x5!s4$Ni2O4__x6!s4$OQ!#3:5!#7N%f3!#:>$!#b}+!#x7&Q49f6O2!#c+%5!#8B$8!#:l&4Q1Uf7f8!sS&f8f7O!#xd&6!s2%`!s2$Q!#67&4X!sT%!#;C?!#;OC!s+$N!s+$Of0!$>F+!#c<1mfoflfQfRf^fbfcfdO<!#<-,Sfkfn!tq+k!tq/l!tq%!#<4pSQ2YfbO!$<q+!t@-!$<d'eQ!#x]$4ZO2O6g01Uk!#;:+!#:{,g01VLS4aO!#:,'a!$=U$!#9u&!#9o$Q2PO3eO9!#F#%1XQ!$E3$!$Ds1IQ2KO4Q2M!tS&i2P3EXT!sj$Pi2Q2RL!s2$Q!$8R$n21110!s#$12!s/&!sF$C!s+$0!sL'0!sL-123!sL+i2R2E!sx%R!sR7!sx/i2S2N!s~%S!tLCi2T2AR!s2$T!s~=i2U2R!|0%Ui2V2R!$%%$V!tXEW2R!$%c$W!sREX2R!wJ%X!sREY2R!$'#$Y!sR?!#jJ$Z3AAB!sS$Zi2[2BH!s2$[i2\2B!vq%\i2]2H!$Az$]i2^2WM!s2$^i2_2MU!s2$_i2`3AUX!s3$`i2a3ER!vW%ai2b8ALLOCINJ!s8$bi2c2HP!s2$ci2d2wh!s2$di2e2wl!s2$e!s+$1i2f2a!tH%fi2g4err!#A8$gi2h2dd!s2$hi2i2m'!s2$i!s+$4i2j1!u3%ji2k2!$hH%ko").
Qed.

  (** memset_spec with Z arguments, a zero fill, and the post handed to a continuation (as ZiCopyWalkULem.memcpy_Z) *)
  Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D n : Z) (junk : list byte),
    0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
    rw_cells psegs m D [CB (Z.to_nat n) junk] -> mem_inv psegs m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
       evt psegs Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_memset) fc None m (seg_rom psegs)).
  Proof.
    intros until junk. intros D0 DH N0 DST MI K.
    eapply evt_cut.
    { eapply F_memset.memset_spec with (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit n) by dlia; [exact DST| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by dlia.
    change (0 mod 256) with 0 in DC.
    eapply K; eassumption.
  Qed.

  (*               (3): P3 (the window refused: the state block freed, Z_MEM_ERROR) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  (*               (3): P3's second half (the window refused, the state block freed, the POST) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_p3b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A1 : Z),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegs m3 m3z),
      forall (MI3 : mem_inv psegs m3z),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegs m3z (A1 + 32) [CB (Z.to_nat 7176) body1]),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ZS3 : rw_cells psegs m3z src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegs m3z S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegs m3z dst [CB 112 dj]),
      forall (FR1 : rw_cells psegs m3z (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ST3 : stk psegs m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (ZZF3 : rw_cells psegs m3z (src + 72) [C8 (Z_to_bv 64 (addr! AddrU.f_fa_zfree_hook))]),
      evt psegs (λ ms' : machine_state, implM psegs (liftP (raw_free q1) (sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2))) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegs ((modify (λ d0 : DS, sd_blocks d0 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d0)));;; ret ()) pr.2) s' (λ (pr0 : () * DS) (s'0 : PState) (ms'1 : machine_state), implM psegs ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := zg_tick (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_sched32 := zg_sched32 (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_cfg := zg_cfg (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2 |}));;; ret (None, Z_MEM_ERROR)) pr0.2) s'0 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'1 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'1) ∧ (∃ (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'1 with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms'1) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6z) TEmpty) (Some a5z) TEmpty) (Some t2z) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 (2 ^ wbits))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) (TNode (TNode (TNode TEmpty (Some a7z) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0z) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4z) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6z) TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some t3z) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1z) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4z) (TNode TEmpty (Some t5z) TEmpty))))) FR' (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook)) fc' None m3z (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3 ZZF3.
    pose proof (@ATOP_lo rc) as AL.
             eapply evt_cut.
             { pose proof ZAD as ZAD2. unfold zalloc_hook_denied in ZAD2. eapply ZAD2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv3)
                 (items := 2^wbits) (size := 1); [| dlia| dlia| unfold HOOK_HDR; dlia| exact GB2].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_U; dlia|]. split; [dlia|]. split; [exact AB|].
               split; [dlia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|]. exact CFG. }
             cbv beta. intros ms5 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                                   & m4 & E5 & FRM4 & HP4 & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms5. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             (* the cells at m4, across the refused hook *)
             assert (ZS4 : rw_cells psegs m4 src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (DST4 : rw_cells psegs m4 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; dlia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegs m4 A cs)
                 by (eapply rpres_rw_cells; [exact RP4| exact FR1| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear ZS3 IS3 DST3 FR1 BODY1 HDR1 ZZF3.
             pose proof ZS4 as ZS4'. apply zs_cells_split in ZS4'. destruct ZS4' as (_ & _ & _ & ZZF4 & ZOP4 & _).
             (* zlib 1.4: mv s3,a0 ; bnez a0 (not taken) ; ld a2 = zfree ; ld a0 = opaque ; mv a1,s0 ; jalr a2 *)
             zstep. zstep. bf BG4. zstep. zstep. zstep. zstep.
             clear ZZF4 ZOP4.
             (* the zfree of the state block through the hook: ONE raw_free *)
             apply evt_done.
             eapply implMD_liftP.
             { eapply ZFR with (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (p := q1) (A := A1) (n := req_fa 1 7176) (lo := lo) (ab := ab)
                 (errv := errv3);
                 [exact HP4| left; reflexivity| exact ERR4| exact AUX4| exact MI4| rewrite USP; exact ST4| exact ATL
                 | rewrite USP; unfold HOOK_STACK_U; dlia| rewrite USP; dlia| exact AB| exact TP]. }
             cbv beta. intros [] pst4 ms6
               (t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4''' & t5''' & t6''' & m6
                & E7 & HP6 & SO6 & MI6 & ST6 & ERR6 & AUX6 & RP6).
             subst ms6. rewrite USP in RP6, ST6.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xe4)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xe4)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND4.
             change q1 with (blk_id (q1, A1, req_fa 1 7176)) in HP6, RP6.
             rewrite (lb_remove_head' _ _ ND4) in HP6, RP6.
             (* the model: the block leaves the table; then the counter and the result *)
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR6 : rw_cells psegs m6 A cs)
                 by (eapply rpres_rw_cells; [exact RP6| exact FR4| left; dlia| simpl_sizes; intros a Ha []])
             end.
             assert (DST6 : rw_cells psegs m6 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP6| exact DST4
                   | eapply rclient_range_mono; [| exact DSTR]; dlia| intros a Ha []]).
             (*          's cells at m6, across the free *)
             match type of AEF4 with allocinj_cells _ _ _ _ ?dd4 =>
               assert (AEF6 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m6 dd4)
             end.
             { destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)).
               unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4.
               unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
               split; [eapply rpres_rw_cells; [exact RP6| exact AR4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact NC4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact EL4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               exists rest4. split; [exact RL4|].
               eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RP6| exact EXT4
                   | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia| intros a Ha []]. }
             clear FR4 DST4 AEF4.
             assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
             (* zlib 1.4: + 0xe4: and a1,s2,7 ; bnez (align) ; mv a0,s2 ; li s0,0 ; li a1,-4 ; j + 0x10c: the failure tail *)
             zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
             zstep. zstep. zstep. zstep.
             eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
               [exact ST6| exact MI6| dlia| dlia| exact FR6| exact DST6| dlia| dlia| exact DA|].
             intros m' dj' MUf WMf MIf STf DSTf.
             rewrite Z_to_bv_bv_unsigned.
             assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
             pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
             destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP6 AEF6 ERR6 AUX6 MUd WMf DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
               as (HPz & AEFz & ERRz & AUXz & RPz).
             apply implM_modify_ret'. apply evt_done.
             (* the POST: nothing granted net, Z_MEM_ERROR *)
             destruct AEFz as (ARz & NCz & ELz & (restz & RLz & EXTz)). unfold dd_tick in *.
             do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
             split; [reflexivity|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd; cbn [blk_remove]; rewrite N.eqb_refl;
                     rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; cbn [fst snd zg_tick]; dlia|].
             split; [intros b []|]. split; [constructor|].
             split; [exact I|].
             split; [cbn [app]; exact HPz|].
             split; [rewrite SO6; exact SO3|].
             split.
             { unfold allocinj_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact ARz|]. split; [exact NCz|]. split; [exact ELz|]. exists restz. split; [exact RLz| exact EXTz]. }
             split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
             split; [unfold Z_MEM_ERROR; dlia|].
             split; [unfold Z_MEM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
             split; [| exists dj'; exact DSTf].
             eapply rpres_trans.
             { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                 [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [exact RPm|].
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP4| dlia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [| exact RPz].
             eapply rpres_weaken; [exact RP6| dlia| auto| intros a []].
  Qed.

  Lemma copy_walkU23_p3 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegs m src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegs m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegs m1 src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegs m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegs m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 (AddrU.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => λ s12 : zghost, ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrU.f_fa_zalloc_hook)) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                         & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrU.img_lo \/ AddrU.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
             assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegs m3 A cs)
                 by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
             (* the new block apart from the regions (hidden: lia is exponential in visible disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FZ3.
             unfold req_fa in FZ1, FZ2, FZ3.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FZ1 (conj FZ2 FZ3))).
             clear FZ1 FZ2 FZ3.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
               unfold req_fa in FAa. dlia. }
             (* the first grant joins the table; the replay then reaches the zfree of block b *)
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implM_getD'. cbv beta.
             rewrite d_blocks_sd. cbn [blk_lookup]. rewrite N.eqb_refl. cbn beta iota.
             apply implMD_bind_cps.
             apply implM_prefix'.
             (* zlib 1.4: beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s3 ; jal memset : memset(copy, 0, 7176) *)
             zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [dlia| dlia| dlia| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
             (* everything at the memory after the fill, under the old names *)
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegs m3z src cs)
                 by (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia])
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegs m3z S cs)
                 by (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia])
             end.
             assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
               by (unfold hide in FAz; destruct FAz as (_ & _ & F3);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegs m3z A cs)
                 by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia])
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegs m3z l h)
                 by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; dlia) ltac:(unfold req_fa; cbn; dlia) ltac:(dlia))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             (* zlib 1.4: ld a0 = S->window ; beqz ; lw a1 = wbits ; li a0,32 ; bgeu (trap) ;
                ld a3 = zalloc ; ld a0 = opaque ; li a2,1 ; sllw a1 ; li a2,1 ; jalr a3 *)
             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & ZZF3 & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (Stdio_pure.sx32_small wbits) by dlia. zstep. zstep. bf BG3.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by dlia. zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
             (* the window's zalloc through the hook: refused (the second tick) *)
                (*               (3): this branch is copy_walkU23_p3b (above) *)
                exact (copy_walkU23_p3b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3 ZZF3).
  Qed.

  (*               (3): P4 (both grants: Z_OK with the copy's state and window) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  (*               (3): P4's POST as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_p4post :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A1 : Z),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegs m3 m3z),
      forall (MI3 : mem_inv psegs m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegs m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (errv4 : word),
      forall (A2 : Z),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (body2 : list byte),
      forall (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegs m4),
      forall (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A2)),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= win ∨ win + 2 ^ wbits <= A1))),
      forall (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src ∨ src + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= S ∨ S + 7176 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= dst ∨ dst + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= win ∨ win + 2 ^ wbits <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= A1 ∨ A1 + (32 + 1 * 7176) <= A2))),
      forall (LWB : length wb = Z.to_nat (2 ^ wbits)),
      forall (ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 : word),
      forall (m5 : mem),
      forall (MUT : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176); (A2 + 32, A2 + 32 + 2 ^ wbits)] m4 m5),
      forall (WMT : wmono psegs m4 m5),
      forall (MIT : mem_inv psegs m5),
      forall (NSC : rw_cells psegs m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' (A2 + 32) b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5)),
      forall (DSC : rw_cells psegs m5 dst (zs_cells z0 (A1 + 32) (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (WCC : rw_cells psegs m5 (A2 + 32) [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) body2)]),
      forall (ST5 : stk psegs m5 lo (bv_unsigned sp)),
      ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t65) TEmpty) (Some a55) TEmpty) (Some t25) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a75) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t05) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a35) (TNode TEmpty (Some t45) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a65) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a25) (TNode TEmpty (Some t35) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t15) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a45) (TNode TEmpty (Some t55) TEmpty))))) FR'' (ret_pc ra) fc'' None m5 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst4 (LB ++ NL ++ LBL) m' ∧ ps_so pst4 = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= Z_OK < (addr! (2^31)) ∧ Z_OK = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) ∧ (∃ (b : N) (ow : option N) (A : arr), iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))) with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5.
    pose proof (@ATOP_lo rc) as AL.
             pose proof (rclient_range_statics _ _ _ _ _ _ HP DSTR ltac:(dlia) ltac:(dlia)) as (DE & DA).
             assert (DA1 : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
               by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; left; exact Hb]).
             assert (DA2 : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
               by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; right; exact Hb]).
             assert (STh : hide ((dst + 112 <= RERRNO \/ RERRNO + 4 <= dst) /\ (dst + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dst)
                                 /\ (dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst) /\ (dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)))
               by (unfold hide; exact (conj DE (conj DA (conj DA1 DA2)))).
             clear DE DA DA1 DA2.
             destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)). unfold dd_tick in *.
             unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4, STh. unfold RERRNO in ERR4, STh. unfold RAUXV_CELL in STh.
             assert (AR5 : rw_cells psegs m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact AR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
             match type of NC4 with rw_cells _ _ ?X ?cs => assert (NC5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact NC4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
             match type of EL4 with rw_cells _ _ ?X ?cs => assert (EL5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact EL4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
             match type of EXT4 with rw_cells _ _ ?X ?cs => assert (EXT5 : rw_cells psegs m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & _ & S4);
                   eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT4| exact MUT| exact WMT| cbn [disjoint_from]; dlia]) end.
             assert (ERR5 : rw_cells psegs m5 (addr! RERRNO) [C4 errv4])
               by (unfold hide in STh, RAh, RBh; destruct STh as (S1 & _ & _ & _);
                   eapply rw_cells_transport; [exact ERR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
             assert (AUX5 : rauxv_ok m5 ab)   (*               speed: dliak (was 3.5 s) *)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & S2 & _ & _);
                   eapply rauxv_ok_frame; [exact AUX4| exact MUT| exact WMT| unfold RAUXV_CELL; cbn [app fst snd];
                   constructor; [cbn [fst snd]; dliak| constructor; [cbn [fst snd]; dliak| constructor; [cbn [fst snd]; dliak| constructor]]]]).
             clear AR4 NC4 EL4 EXT4 ERR4 AUX4.
             do 18 eexists.
             exists [(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2^wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))],
                    [(q2, A2, req_fa (2^wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)].
             split; [reflexivity|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd, ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; dlia|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; intros b [E|[E|[]]]; cbn [fst] in E; subst b; rewrite Z2N.id by dlia; dlia|].
             split; [rewrite (m32_small (d_alloc_n d + 1)) by dlia; constructor; [intros [E|[]]; apply Z2N.inj in E; dlia|]; constructor; [intros []| constructor]|].
             split; [cbn; repeat split; reflexivity|].
             split.
             { apply RHEAP_perm with (LB := (q2, A2, req_fa (2^wbits) 1) :: (q1, A1, req_fa 1 SIZEOF_inflate_state) :: LB ++ LBL).
               2: { eapply Permutation.perm_trans; [apply Permutation.perm_skip, Permutation.Permutation_middle|].
                    apply Permutation.Permutation_middle. }
               eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MUT| exact WMT|].
               constructor; [apply rclient_write_ok_cons, rclient_write_ok_cons; eapply rclient_range_wok; [| | exact DSTR]; dlia|].
               constructor.
               { unfold rclient_write_ok. right; right. exists (q1, A1, req_fa 1 SIZEOF_inflate_state).
                 split; [right; left; reflexivity| cbn; unfold req_fa, SIZEOF_inflate_state; cbn; dlia]. }
               constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q2, A2, req_fa (2^wbits) 1).
               split; [left; reflexivity| cbn; unfold req_fa; dlia]. }
             split; [rewrite SO4; exact SO3|].
             split.
             { unfold allocinj_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact AR5|]. split; [exact NC5|]. split; [exact EL5|]. exists rest4. split; [exact RL4| exact EXT5]. }
             split; [exact MIT|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
             split; [unfold Z_OK; dlia|].
             split; [reflexivity|].
             split.
             { eapply rpres_trans.
               { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                   [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; exact Ha]. }
               eapply rpres_trans; [exact RPm|].
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP4| dlia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
               eapply rpres_of_munch'; [exact MUT| exact WMT|].
               intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; left; exact Hd|].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP4 (rclient_addr_cons _ _ _ _ HC) ltac:(dlia)) as FBa.
               unfold req_fa, SIZEOF_inflate_state in FAa, FBa. cbn in FAa.
               split; [dlia| split; [dlia| exact I]]. }
             split; [cbn [LibInvD.inf_blks LibInvD.oblk is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits map fst];
                     apply Permutation.perm_swap|].
             (* zlib 1.4: the copy's window array: the new block's bytes with the source's first whave over them *)
             split.
             { eexists; eexists; eexists. split; [reflexivity|].
               split; [rewrite arr_len_blit; unfold iarr_u8_of; apply arr_len_init|].
               intros i Hi. rewrite arr_get_blit.
               match goal with |- (if ?c then _ else _) = _ => replace c with true end.
               2:{ symmetry. unfold arr_inb, iarr_u8_of. rewrite arr_len_init, ?HWH.
                   repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply Z.ltb_lt]; dlia. }
               f_equal. dlia. }
             exists (q1, A1, req_fa 1 SIZEOF_inflate_state), (A1 + 32), (A2 + 32).
             split.
             { cbn [bmap app is_self_blk is_reqwrap is_reqbits iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite (m32_small (d_alloc_n d + 1)) by dlia.
               replace ((Z.to_N (d_alloc_n d + 1) =? Z.to_N (d_alloc_n d))%N) with false
                 by (symmetry; apply N.eqb_neq; intros E; apply Z2N.inj in E; dlia).
               rewrite N.eqb_refl. reflexivity. }
             split; [unfold HOOK_HDR; reflexivity|].
             split; [right; left; reflexivity|].
             split; [cbn [blk_addr blk_size fst snd]; unfold req_fa, SIZEOF_inflate_state; cbn; dlia|].
             split.
             { cbn [is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. exists (q2, A2, req_fa (2^wbits) 1).
               split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|]. split; [unfold HOOK_HDR; reflexivity|].
               split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa. dlia. }
             split; [split; intros; dlia|].
             split; [unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); dlia|].
             split; [intros _; unfold hide in FBh; destruct FBh as (_ & _ & G3 & _ & G5); split; dlia|].
             split; [exact NSC|]. split; [exact DSC|].
             intros _. eexists. split; [exact WCC|].
             rewrite firstn_app, firstn_firstn, Nat.min_id.
             replace (Z.to_nat whave - length (firstn (Z.to_nat whave) wb))%nat with 0%nat by (rewrite length_firstn, LWB; dlia).
             cbn [firstn]. apply app_nil_r.
  Qed.

  (*               (3): P4 from the copy tail (ZiCopyTailU.copy_tail23) on as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_p4tail :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A1 : Z),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegs m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegs m3 m3z),
      forall (MI3 : mem_inv psegs m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegs m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (errv4 : word),
      forall (A2 : Z),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (HDR2 : rw_cells psegs m4 A2 [C8 (Z_to_bv 64 (2 ^ wbits * 1))]),
      forall (body2 : list byte),
      forall (BODY2 : rw_cells psegs m4 (A2 + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body2]),
      forall (AEF4 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegs m4),
      forall (ST4 : stk psegs m4 lo (bv_unsigned sp - 48)),
      forall (ERR4 : rw_cells psegs m4 RERRNO [C4 errv4]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A2)),
      forall (ZS4 : rw_cells psegs m4 src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS4 : rw_cells psegs m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST4 : rw_cells psegs m4 dst [CB 112 dj]),
      forall (WC4 : hide (rw_cells psegs m4 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (NSB4 : hide (rw_cells psegs m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1])),
      forall (FR4 : rw_cells psegs m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= win ∨ win + 2 ^ wbits <= A1))),
      forall (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src ∨ src + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= S ∨ S + 7176 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= dst ∨ dst + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= win ∨ win + 2 ^ wbits <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= A1 ∨ A1 + (32 + 1 * 7176) <= A2))),
      forall (LWB : length wb = Z.to_nat (2 ^ wbits)),
      evt psegs (λ ms' : machine_state, implM psegs ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2));;; ret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK)) ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2) pst4 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'') TEmpty) (Some a5'') TEmpty) (Some t2'') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 (A2 + 32))) TEmpty) (Some a1'') (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) (TNode (TNode (TNode TEmpty (Some a7'') TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0'') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'') (TNode TEmpty (Some t4'') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'') TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some a2'') (TNode TEmpty (Some t3'') TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 (A2 + 32))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'') (TNode TEmpty (Some t5'') TEmpty))))) FR'' (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x140))) fc'' None m4 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB.
    pose proof (@ATOP_lo rc) as AL.
             (*               speed: the side goals that read one destructed placement disjunction by dliak (was 3.9 s) *)
             eapply copy_tail23 with (W := A2 + 32) (win := win) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc)
               (nx := nx) (za := AddrU.f_fa_zalloc_hook) (zf := AddrU.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
               (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := body2);
               [dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia
               | unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; dlia| dlia| dlia
               | (*        (4): NT, the issued code's no-trap condition, from the new premise *)
                 intros IL; unfold hide in LDh; apply (proj1 LDh) in IL;
                 unfold in_codes, codes_last, codes_lo, CODE_SIZE in IL |- *; dlia
               | split; intros; dlia| dlia| dlia| intros _; split; [dlia| split; [dlia| split; dlia]]
               (*               speed: each placement goal by lia over its one fact (W = A2 + 32, NS = A1 + 32), dlia otherwise *)
               | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); first [solve [clear - D1; lia] | dlia]
               | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); first [solve [clear - D2; lia] | dlia]
               | unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); first [solve [clear - F3; lia] | dlia]
               | unfold hide in FAh; destruct FAh as (F1 & _ & _ & _); first [solve [clear - F1; lia] | dlia]
               | unfold hide in FAh; destruct FAh as (_ & F2 & _ & _); first [solve [clear - F2; lia] | dlia]
               | intros _; unfold hide in FAh, FBh; destruct FAh as (_ & _ & _ & F4); destruct FBh as (_ & G2 & G3 & G4 & G5);
                 destruct (DJ3 WNZ) as [D3|D3];
                 (split; [first [solve [clear - D3; lia] | dlia]| split; [first [solve [clear - G3; lia] | dlia]|
                  split; [first [solve [clear - F4; lia] | dlia]| split; [first [solve [clear - G5; lia] | dlia]|
                  split; [first [solve [clear - G2; lia] | dlia]| first [solve [clear - G4; lia] | dlia]]]]]])
               | exact ZS4| exact IS4| exact DST4| unfold hide in NSB4; exact NSB4
               | intros _; unfold hide in WC4; split; [exact WC4| rewrite Z.mul_1_r in BODY2; exact BODY2]| exact MI4|].
             intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC.
             (*        (5): the issued store is patch 02's under the new premise (ZiCopyU.issued_eq_02) *)
             rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
             unfold WALL, wlen in MUT. rewrite (proj2 (Z.eqb_neq (A2 + 32) 0)) in MUT by dlia.
             specialize (WCC ltac:(dlia)).
             clear ZS4 IS4 DST4 NSB4 WC4 BODY2 HDR2.
             (* the frame and the stack across the tail *)
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR5 : rw_cells psegs m5 A cs)
                 by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                     eapply rw_cells_transport; [exact FR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia])
             end.
             assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 48))
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                   eapply stk_transport_disjoint; [exact ST4| exact MUT| exact WMT| cbn [disjoint_from]; dlia]).
             clear FR4 ST4.
             (* zlib 1.4: mv a0,a1 ; the epilogue: six loads, release, addi sp, ret *)
             zstep.
             zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep.
             apply evt_done.
             apply implM_modify_ret'. apply evt_done.
             (* the POST *)
                (*               (3): this branch is copy_walkU23_p4post (above) *)
                exact (copy_walkU23_p4post d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5).
  Qed.

  Lemma copy_walkU23_p4 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegs m src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegs m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegs m1 src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegs m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegs m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 (AddrU.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (GB2 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      evt psegs (λ ms' : machine_state, implM psegs (match Prog.mbind (Prog.MRet (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => λ s12 : zghost, ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrU.f_fa_zalloc_hook)) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                         & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrU.img_lo \/ AddrU.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
             assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             assert (WC3 : hide (rw_cells psegs m3 win [CB (Z.to_nat (2^wbits)) wb]))
               by (eapply rpres_rw_cells_n; [apply cb_size; dlia| exact RP3| exact WC1| eapply rclient_range_mono; [| exact WRANGE]; dlia| exact WNX]).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegs m3 A cs)
                 by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
             (* the new block apart from the regions (hidden: lia is exponential in visible disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FZ3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:(dlia) ltac:(dlia)) as FZ4.
             unfold req_fa in FZ1, FZ2, FZ3, FZ4.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (unfold hide; exact (conj FZ1 (conj FZ2 (conj FZ3 FZ4)))).
             clear FZ1 FZ2 FZ3 FZ4.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
               unfold req_fa in FAa. dlia. }
             (* the first grant joins the table now; then the window's malloc is the next model step *)
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_bind_cps.
             apply implM_prefix'.
             (* zlib 1.4: beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s3 ; jal memset : memset(copy, 0, 7176) *)
             zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [dlia| dlia| dlia| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
             (* everything at the memory after the fill, under the old names *)
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegs m3z src cs)
                 by (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia])
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegs m3z S cs)
                 by (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia])
             end.
             assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
               by (unfold hide in FAz; destruct FAz as (_ & _ & F3 & _);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia]).
             assert (WC3z : hide (rw_cells psegs m3z win [CB (Z.to_nat (2^wbits)) wb]))
               by (unfold hide in FAz, WC3 |- *; destruct FAz as (_ & _ & _ & F4);
                   eapply rw_cells_transport_n; [apply cb_size; dlia| exact WC3| exact MUz| exact WMz| cbn [disjoint_from]; dlia]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegs m3z A cs)
                 by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia])
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegs m3z l h)
                 by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; dlia) ltac:(unfold req_fa; cbn; dlia) ltac:(dlia))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 WC3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, WC3z into WC3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             (* zlib 1.4: ld a0 = S->window ; beqz ; lw a1 = wbits ; li a0,32 ; bgeu (trap) ;
                ld a3 = zalloc ; ld a0 = opaque ; li a2,1 ; sllw a1 ; li a2,1 ; jalr a3 *)
             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & _ & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (Stdio_pure.sx32_small wbits) by dlia. zstep. zstep. bf BG3.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by dlia. zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
             (* the window's zalloc through the hook: granted (the second tick) *)
             apply evt_done.
             eapply implMD_liftP.
             { pose proof ZAG as ZAG2. unfold zalloc_hook_granted in ZAG2. eapply ZAG2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv3)
                 (items := 2^wbits) (size := 1); [| dlia| dlia| unfold HOOK_HDR; dlia| exact GB2].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_U; dlia|]. split; [dlia|]. split; [exact AB|].
               split; [dlia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|]. exact CFG. }
             cbv beta. intros r pst4 ms5 HR2. destruct r as [q2|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR2|]. cbv beta.
             intros ms6 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                         & m4 & errv4 & A2 & E6 & FRM4 & HP4 & SO4 & HDR2 & (body2 & BODY2) & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms6. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xcc)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             (* the model: the window's grant joins the table; then only the counter and the result are left *)
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q2, A2, req_fa (2^wbits) 1) HP4 (or_introl eq_refl)) as RG2.
             unfold rblock_range, req_fa in RG2. cbn [blk_addr blk_size fst snd] in RG2. destruct RG2 as (RB1 & RB2 & RB3 & RB4 & RB5).
             assert (RBh : hide (A2 + (32 + 2^wbits * 1) <= AddrU.img_lo \/ AddrU.img_hi <= A2)) by exact RB5. clear RB5.
             unfold HOOK_HDR in *.
             (* the cells at m4, across the second hook (rpres over blk1 :: LB ++ LBL at sp - 48) *)
             assert (ZS4 : rw_cells psegs m4 src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (IS4 : rw_cells psegs m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP4| exact IS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
             assert (DST4 : rw_cells psegs m4 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; dlia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             assert (WC4 : hide (rw_cells psegs m4 win [CB (Z.to_nat (2^wbits)) wb]))
               by (unfold hide in WC3 |- *; eapply rpres_rw_cells_n; [apply cb_size; dlia| exact RP4| exact WC3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact WRANGE]; dlia| exact WNX]).
             assert (NSB4 : hide (rw_cells psegs m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1])).
             { unfold hide. eapply rpres_rw_cells_n; [apply cb_size; dlia| exact RP4| exact BODY1| |].
               - right; right. exists (q1, A1, req_fa 1 7176). split; [left; reflexivity| cbn; unfold req_fa; dlia].
               - unfold hide in RAh. intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. dlia. }
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegs m4 A cs)
                 by (eapply rpres_rw_cells; [exact RP4| exact FR1| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear ZS3 IS3 DST3 WC3 BODY1 FR1.
             (* the two new blocks apart from the regions and from each other (hidden: lia is exponential in disjunctions) *)
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FA1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FA2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FA3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:(dlia) ltac:(dlia)) as FA4.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SRCR) ltac:(dlia) ltac:(dlia)) as FB1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SR) ltac:(dlia) ltac:(dlia)) as FB2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ DSTR) ltac:(dlia) ltac:(dlia)) as FB3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ WRANGE) ltac:(dlia) ltac:(dlia)) as FB4.
             assert (F12 : A2 + req_fa (2^wbits) 1 <= A1 \/ A1 + req_fa 1 7176 <= A2).
             { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
               apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
               assert (NE : blk_id (q2, A2, req_fa (2^wbits) 1) <> blk_id (q1, A1, req_fa 1 7176))
                 by (intros E; apply NI; rewrite E; left; reflexivity).
               pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE) as DJ.
               cbn [blk_addr blk_size fst snd] in DJ. exact DJ. }
             unfold req_fa in FA1, FA2, FA3, FA4, FB1, FB2, FB3, FB4, F12.
             assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (unfold hide; exact (conj FA1 (conj FA2 (conj FA3 FA4)))).
             assert (FBh : hide ((A2 + (32 + 2^wbits * 1) <= src \/ src + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= S \/ S + 7176 <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= dst \/ dst + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= win \/ win + 2^wbits <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= A1 \/ A1 + (32 + 1 * 7176) <= A2)))
               by (unfold hide; exact (conj FB1 (conj FB2 (conj FB3 (conj FB4 F12))))).
             clear FA1 FA2 FA3 FA4 FB1 FB2 FB3 FB4 F12.
             assert (LWB : length wb = Z.to_nat (2^wbits))
               by (unfold hide in WC4; pose proof (rw_cells_wf _ _ _ WC4) as WF; cbn [cells_wf cell_wf] in WF; tauto).
             (* zlib 1.4: mv s3,a0 ; bnez a0 (taken) *)
             zstep. zstep. bt BG4.
             (* + 0x140 .. + 0x118: the three memcpys and the field writes (ZiCopyTailU.copy_tail23) *)
                (*               (3): this branch is copy_walkU23_p4tail (above) *)
                exact (copy_walkU23_p4tail d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 errv4 A2 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB).
  Qed.

  (*               (3): P2 (no window: Z_OK with the copy's state only) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  (*               (3): P2's POST as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_p2post :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WINP : 0 ≠ 0 → 0 <= wbits <= 23 ∧ 0 + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegs m 0 [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) 0 (2 ^ wbits) ∧ no_hookX 0 (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (WIN0 : 0 <= 0),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : 0 ≠ 0 → dst + 112 <= 0 ∨ 0 + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HIWB : is_window_blk s = None),
      forall (HWIN : 0 = 0 ↔ (@None Prog.blk) = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegs (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegs m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegs m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (errv3 : word),
      forall (A1 : Z),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrU.img_lo) ∨ (addr! AddrU.img_hi) <= A1)),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1))),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegs m3 m3z),
      forall (MI3 : mem_inv psegs m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegs m3z RERRNO [C4 errv3]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 : word),
      forall (m5 : mem),
      forall (WMT : wmono psegs m3z m5),
      forall (MIT : mem_inv psegs m5),
      forall (NSC : rw_cells psegs m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' 0 b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5)),
      forall (DSC : rw_cells psegs m5 dst (zs_cells z0 (A1 + 32) (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (MUT' : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176)] m3z m5),
      forall (ST5 : stk psegs m5 lo (bv_unsigned sp)),
      ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t65) TEmpty) (Some a55) TEmpty) (Some t25) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a75) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t05) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a35) (TNode TEmpty (Some t45) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a65) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a25) (TNode TEmpty (Some t35) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t15) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a45) (TNode TEmpty (Some t55) TEmpty))))) FR' (ret_pc ra) fc' None m5 (seg_rom psegs) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegs) ∧ frm0 fc'0 ∧ sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1))) <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst3 (LB ++ NL ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1))) ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= Z_OK < (addr! (2^31)) ∧ Z_OK = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks (iset_self_blk s (Z.to_N (d_alloc_n d)))) ∧ (∃ (b : N) (ow : option N) (A : arr), iset_self_blk s (Z.to_N (d_alloc_n d)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk (iset_self_blk s (Z.to_N (d_alloc_n d)))) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ 0 = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiCopyWalkUProof ()) [] "#=S$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp'2p'3p'4p'5p'6g005Tg006`S10g007iS11g008jS12O3S13g0000S14g0019S15g001YS16O1Q15Q16O1g002gS17g003JS18g003hS19Q!s%1g004MS1:O1O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1S1Ag0052S1BQ17Q18Q!sP%CO1S1DO1pB1!tb$EQ1A!s%wg01WYQ!u?$U<S1F!u6$!u-&GO1Q1AO2S1H!tj'!u2$IO1S1Jg009mS1KQ1K!sn%XES1LQ!s7&K!vP$DO1S1MQ!s%?K!s%5g00:KS1Np,2rcfjg00cNS1OQ16fifhO3fgO4g01YfS1Pg01[6S1QQ10Q11Q12flO4fiO2Q1Eg00@LS1Rg00<lS1Sf0g00TDS1TQ!wx4!s%1FQ!v$&F!s%'!x2$UO1S1VO1S1WO1!s$,S1X!s5/!s9%Yg00B`S1Zg00C@S1[g00Uag00VfS1\Q1CQ1T!w0%2!ym$EJS1]Q1[O1O3S1^O4Q1RQ1Sf1g00LGS1_Q1Y!sY$!tX$`O2S1aQ1ZQ!t#$DES1bQ1\Q1@g00WLS1c!v/,oO4O2O1!sS%Q!sN-XYS1d!sN6!tU'O3!tT+2Q!tO,!{'$eO2S1f!tO+YfS1g!t#+ZkS1hg00\3S1ig00]@S1jg00^RS1k!t?,pO4!uu$!tC14Q1Mg00SJS1lg00`5S1mg00`TS1nQ1Df0O2S1og00a4S1pg00aKS1qQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00ajS1r!$^x$sO1S1tO1S1u!s7%v!s,%w!s,%xO1S1yO1S1z!s7%{O1S1|!$_h2!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$mS1}Q1nQ1iQ1jQ!%a>-r!%a>'3!%bM%5Q!%ezJ!%e}$VO1S1~!tK@20!%c3'bIS21Q1}Q1OQ1Dg00ckS22Q1KQ1DQ1\Q1CO1S23!tu3s!tu$4f1O3O2!%c70!u'$6!u'-F!tw1!%gF424!%ef'fN!%d-0g00EjS25!%iu$qfPO3g01\BS26Q1Sf8O2g00JZS27g00N5S28!sP$O1fSO2Q27Q1_fT!v_@?!tQ%9!t\,!%l`$2;O1S2<O2g01]FS2=Q1@frO2!s}%!s5%sO2fT!s7$fUg01^0S2>!t;'!sl&?!s6$!wf+GO1S2@O1S2A!sF%BO2S2CO2Q1l!%l\$SdS2D!t-&uO2Q1e!uZ$RlS2EO3!sM$Aft!%h,&1^M!yA%lQ1KQ!s_+xO2Q2?O2Q2E!vO$_YS2Ff[O1g00R5S2G!u:$EQ!%j9,p+01@O4S2H!t>%PS2IQ2HQ2>Q!u;&>O1S2JO2S2K!u}+EQ!%jT,p+01AO4O2Q2IQ1_!sA3BO4!tc&!sy+F!s%-!vO&LO1S2MO1S2NO1S2OO2S2P!wL$UkS2Q!%p#%!u8'f0O2S2RQ2If0Q1TQ!x6$2O2i201bpB0120!zv/p+01CO4!v2$`YQ!%p9,p+01DO4!u&3D!uE'2Ef\!yh+]!yh3!u+%SO1S2T!u=%UO1S2VO2Q!xK,Q2Df^!s`$<O1S2W!we,adS2X!}8$6p+01Fp+01EO3!x;%!vY%2f_Q2VO4g01c<S2Yf`Q!t,%!ti$_!ti+`!ti1!}2'2U!te%Z!},/[!tm4aQ!te+Q!t`/Kp+01J!t`/GO2fbQ2[O4Q2YfcQ!ss%!w\'XO2S2\Q2IfXQ2P!yD%GQ!s8+K!s8+7g01dPS2]ffO1fU!u=$fUQ1_Q!s9%g017CS2^g01e`g01g1O2S2_O2!sz4!yj+?O1S2`O2S2aO2O2S2bQ2bg016jS2c!ua'E!uZ$S2dO1S2e!so$!u2']!tS%!xR$!}\$!tz+!te$E!t9%f]O2S2f!v`'2G!#5O$p+01Q!{}$ZQ1[Q21g01h?S2gQ2fO1f`!#6'12G!w,0!se$R!w,/O!wT$Q2f!sS&Y!s4&!w2-!zU%f\!s=$!s$/!%{u$!}]&2E!yC+l!yC+mQ!za6n!xr:Wp+01V!tk/SO2fo!zT'h_fp!su&!t&$q!s3$fuO2Q2eg00TbS2h!sB&s!sO&E!sT'!vu,eO2O2fs!u6-!#5o%1j2fuO1ff!#5D&g01kKfv!s92lefw!s9-Bg01n?S2i!ya$oLS2jfx!s2$DmS2kQ2iO1O3g020kS2lQ2d!s\%!s>$Q!sF&!s-'O3S2mO2g021DS2nQ2lg022WS2ofwfhO2Q!s/$g!wC$1!wf,z!v1+z!um&a!yi-2EfyO2S2p!sJ&y!|X&!sJ2{!sk+{!sk1n!sJ$!vw$!w^+!{c$qf}!sZ+}!sZ$S2rQ!#;f'!t,+!sa%q!t01[O2S2s!sT>|!sT+|!t&&t!sT<t!tX'2rf|!sB%!s?'!tC&2s!s?%!s$+1g00G;S2uQ1Zg00H?S2v!#8H$O2S2wg00H_S2x!&%\&_!ur,aO2S2yg023gS2z!#>%0!#9[+{O1S2|O1S2}O1S2~O1S30O2Q2yO4Q1]Q2wO1S31O3p+01cfhO3g00I?S32!~B&dfi!yM$4ES33Q1Sfjp+01E!tY0cO2Q30O2O4Q1M!#3H&!#AL1F!#AU,FQ2NO1S34O1S35O!#A\236ft!vM$ft!#<&,!ss1!s]77!w9%7Q36!}D%7fvQ37!~Q,=Q1@!#?6$!u50hO2S38!u8%2O2g010HS39Q38Q1TQ!vR%:O2!u}$5G!xi$p+01op+01n!#3=+mp+01lO3fpp+01I!t7'!u~/F!v/4!s;2U!uL3!s$22S3;!u86i!wG'2p+01gp+01Lp!#:l+<Q1lg01GGS3<g026Y!#AE120O4!#Fv1!s<&O1!#>f1!s;$3g027nO3!s?$4g028NS3=g029UQ1SQ3=g00_[S3>!&37%!s/~!s/AHQ1H!s/$JQ1J!s/$EQ1E!sJ1!#BD&1lQ3=fCg02:VS3?g02;XQ!w472B!w4+S3!s7$Ap+02@fBfAf!s6$<!s[%p+01^O2!sh+f0Q2JO2S3AO2f?f>f=f<f;f:f9!sV,_!sV+2[!s1'p!#5@$p+021!wI$!z<,!z6,p+01kf8f7f6f5OOf4g02<ZS3BQ3;O1f3Q2kQ1AO1S3Cf2g02=`S3DQ1SO1O7O3!}k$Ff3!#7u$!&6C&EQ1ZQ2vQ2v!xX$KO2S3E!s-&FQ2xQ!s4$Q2x!sE%fFf0O4g02>iS3G!{`$:O1!#6b$3HO4!|9+2Fp+02EO3S3IO3f2!#>1$1lg02@4S3Jg02A?S3KfEO1Q3Kp+02GO1!tt%!&3`%f!#O?%Q!&3G&Q2^!t@2L!&3%32G!x`$!&99$!sn$3Q1_f1!w]&M!#@Z'Q2gQ3LO1f0!#@U0i214bodypB0121O2Q2Gg00;[S3N!|0%Q1Sg00>4S3Og00?AS3P!w4$BES3Qp+02HO1O7!w4$6!u>$O2S3R!tg$3!s6$p+01d!#4X%3@O2S3S!v<&!un%g00ARS3T!#PV+1!u[5!#PT&!st$c!}e$CUS3UQ3IQ3Sg02DbS3V!~z$f2O5!#://!s$+i221A!u_$!s3$35errv'!s7$3O2i242m!s4%4O2i253fc!s5%5O2i263FR!s5%6O2i273t6!s5%7O2i283t5!s5%8O2i293t4!s5%9O2i2:3t3!s5%:O2i2;3a7!s5%;O2i2<3a!sq&<O2i2=3a!sq&=O2i2>3a!sq&>O2i2?3a!sq&?O2i2@3a2!s5%@O2i2A3a1!s5%AO2i2B3t!sD&BO2i2C3t!sD&CO2i2D3t0!s5%DO2i2E4ms'!s6%Ef0O3!#3W%!s%HHQ1JQ!&Bz%K!},'1lQ3JQ3KfF!{Z+H!{Z$3U!|F,H!{q%3Q39!#4=+DO2Q3:O2Q!xA%Lf4O5!#G#%3!#Fm-4Q1eO!#Fm&!#R0$_Q2JQ3LO2S3W!#@v'6Q!s3%!#@s+Q2nQ!#FQ'7!sE%!#:v'2;!#<l$XO1S3Y!sl&!#ZfB!#N]-!s$/S3Zf7!#AO$!#Cx/1_f8!tF$S3[p!#=I$!s=%!s3$!#HO$8O!#Bl/!sO%f!sO/f!~x$!sO'!sL-g!sL/g!su-!tY&!xKNEQ2uQ1ZQ2wQ!#C=,fH!#3j%\Q1_Q3\!tW$O4Q31O3fJ!yW$32Q1SfKf!xb$RQ1M!xh0bp+02a!#KZ,2^O2g02F2S3]p+02;O1fN!xi$!#7d&bQ1ZQ!#7N7cfMO4Q!#790c!t4$O3O3f5O4Q!#5#,Q3OQ3Pf6Q!#4p$fO1O7!#4=%7Q!#48-P!#482!#45%8p+02C!|2QE!v-&H!v:$!#6'$1O2!&E/,fb!vq&^g02GAS3_p+02!tq$Dp+02L!tD$p+02!|[$Bp+02JQ2Ep+02Ig02HUS3`p+02PQ3^p+02AO3Q!s81@O3p+02H!wz$^Q39p+02?!sH$O!#BJ$2GO>!#aA'!sS$Rg02IcS3a!so%1_fc!tv$!#D73F!#D19!s5$2{O1S3bO1S3c!{~%d!|?;e!t$=!s;'!sc=fp!#<|&OO6O4!zz5p+02S!|#%2S!|#$O4!{E6d!wR&g!vI$g!{E/O3fLf4O3!#;$%5p+02Y!{,+37O2O4g02K7!#3u%!#3FG!s%KFQ!w4?!s%:34!vM9!s$aS3h!#6R-g02L@!#Jj&3>!}?+3=p+03<!z8$3;!vF,9!z-%VQ2Vp!{?&1VQ1]g01<?S3i!&Vl$3!#UU$=gS3jQ1K!s3$>ES3k!s3'AQS3lg01?GS3m!s;'@2S3ng01@QS3oQ3og01A1S3pg01B5S3q!#Vo$NRS3rQ1KQ2EO2S3sg01CCS3tQ!s<&VO2S3uO4g01DMS3vO7g01F3Q!t6&Q3pO2S3wg01FUf0f2g012JS3xQ3<g01GgS3y!#:M$!s6$HGf0f2O2Q3yO3dg01I3!tJ%f1O3O4S3zi2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$H!#;:%2VO2f0i2I7__arith!sD$IS3{g00ndS3|Q1lQ1mQ1nQ1Dp+02=O2S3}Q1pQ!#o19p+03?!#o4$S3~O2S40!#ZF+0oKS41Q3}O1S42g00okS43Q2EQ39Q1TQ2:O1S44Q41Q3~O1S4!#Bm$3S46g010eS47!t\$K!te%O1Q41!t&%O1!s?$mg011J!#=}%41f1!sI$f0O1!tS&mf1f0O3g011g!s1$2O3i2J1!#FD$Ji2K1x!s1$KS48Q3}Q42Q3!~:$42O2Q40!~E&!u+'!sj&2i2L1m!s_$Li2M1n!s1$MS49Q44Q45O!xO$dS4:!tu%!u<'!&ZJ$13JS4;Q41!s%'9g013jS4<Q1}Q44!tP'4O2S4=Q3~Q45!s:'5O2OBO<p+02<O4Q!vG$4QS4>!wd<@!wd&4?!#3f$2E!tB$?O1O2Q!s^&!xZ$?O2S4@!sK0@!}d%156S4A!w~&!wv%!t<;B!#u0%!t@$B!#?Q%G!#Bq$Q!s7$!ws&3!s7'S4CQ4BO3!#@N%7Q4B!#aj$!sO&CQ2EO3O!wU$3!tRHC!tR,O2!w8%5XS4D!#3W+>O2S4E!#DB%!ud%E!s1+1eO2S4F!|B'!s]-@O!#q`$!#c<&!#cB%4!v]$[!#e$%7!#<V%[!sw+2WO2S4!#qD&!#=8$]!s<$!so1g02MdS4HQ2?Q2!v8$I!vW&!wb%J!sh'!vv$!s?%C!si1S4K!sK'!sY$Lg01P@S4Mg02NLS4N!t&%f1O3pB0000i2N2Ha!z}$NS4OQ4LQ4M!si'!t'/!sF$PQ!tl&JO2S4QQ!ta,J!ta,K!ta3R!s|&!tL&J!tL,!tF'S!tF1K!tF3T!tF'`O2S4U!tF-`!tF,a!tF3V!tF1`!tF5W!tF1a!tF3X!tF'OO2S4Y!tF-O!tF,P!tF3Z!tF1O!tF5[!tF1P!tF3\!yj&f!yj2fO2Q!y_2h!y_6Q!{R/!wq$]!#w:%!s_$4]O2Q4L!{G6LO!#yH$!{G8g!t[2g!t[5i!t[9fy!|y&pQ!|f-f{!|y&^!{m316IS4_fz!s\&!#r-&1e!#r-$4`O1S4a!s<%f{Q1_Q2^Q1eg017`S4b!t#&O2Q4^O2O3!s}+8=S4c!sD&!x+&!tP%d!#4%%!tf%|!s<&!sL&4e!~S0g018dS4f!sM&Q2I!tg&2S4g!#5B%1eQ2Df}!sn&!#No%4h!sL$!sn-9KS4i!sM&Q4`!#5H&bf~!#Qe+!sS+:1S4j!s@'!sS+!w>$1@!s<$!s0$!sX/WS4kg01;3S4l!sM,S4meQ4mQ4_p+02o!xD&!#v3'W!w'&nO1S4o!s<%p+030!w-&2WQ4b!s7%!x[%!tR%!s5+!tO'Q4c!s=,!|:'WO2S4p!w4/p+031!s?&q!w7&q!y]0Q4f!sK,!so$W!w5&r!#9Q&W!so&2!so&s!w8&s!w80Q4i!sK,Q4n!w6+p+033!t,&!w9+Q4j!s>-!sT+!t7%4!s<$!s0$!sV,kQ!w,$!sC&S4teQ4tQ4!#dl+!#Uy$?!w50?!w5&uO1S4v!s<'!sW'ZO2S4w!w@'?Q4bQ4w!}Y&Q2D!s3,!w<-!s;'Q4J!w//!s{,[O2S4x!#8p%y!w:&y!~W0Q4fQ!sI&!w#$?!w8&z!w8'?!sx0\O2S4{!sx&!#s<%4|!wC3Q!sI&Q4u!wA+!sj,]O2S4}!$-O+!wL+Q!s<'!s]+!tI/^O2S4~!sG&~!wS1Q!s?&S50eQ50!{X%3<!x@&!{B-=!{B3=!{B1=!{B9!s=%Q!{75>!xp%51!v]%51!{77!sK%Q!{+5?!sd&!#r0%52!{+7?!{+8@!{+:@!{+8A!t7&3!s3$!{/5!sF'4eQ54!v\&@!v\5A!v\3A!v\'53!vR4A!vR;B!t;&5!vR&5!vR7B!vR;C!sd&6!vR&6!vR7C!vR8D!vR:D!vR8!#4s$!s0$!vO5!#58%57eQ57!~X0jO2S58!#7c%a!~E3kO2S59!#:g'Q4bQ59!#:c&2D!s3'S5:!~H1!s>&Q!#:_0!s~,lO2S5;!sb&<O2S5=!vz$<!#:p/Q4fQ!sL&Q!#:a0!sp,mO2S5>!sp&!#?1%5?!~@4!sI&!#:k-!sj,nO2S5@!#:y2Q4jQ!s<'!#:u,!s],oO2S5A!tI&BQ5!zg2Q!sB+CeQ5CQ1K!s%=ZQ3ig01KDS5Dg01L0S5E!#J?$LYS5F!sJ$sO2S5GQ!s?$Q!s:&qQ1rO1O2S5H!s9'rO2S5IO3S5JO3S5Kg01MBS5L!#pC$3!$+x$5M!#W?,<kS5N!s{$!s+-!#WQ%f9!s63g01=IS5OQ1Kf8O2S5PO4O4S5Qf2!sK'O4S5Rf1!sv0!sW%5O2S5Sf4!s;07O2S5Tf9!se,O4S5Uf3!sL06O2S5V!t^+!sA/9O2S5W!sg/S5X!sv1O4O4Q!#Yh+>cS5Y!#XS+nQ3o!s%$pQ!s=9g02O0S5Z!sY83l!s=9q!vV$r!w\$!xv$[g02OTS5\Q3sO4Q3vO7O6S5]Q2kQ3oO1!sp@g01B`S5^!su$!$C$%2S5_Q5\g01CjS5`!sL$2P;S5a!v;$[Q!sU&WO2O3!s3'GO2S5bO3!tP'8!tM+!v1:!uVF3hO2S5cQ3t!t4':O2S5d!t2&!t0asg01O5S5e!t&&2T!#cN$vO7S5f!t&bQ!s}+!#ba%GO1S5gO1S5h!t5-i!t5l2@!s}-j!u4mU!s}-k!s}`5bQ!za/!sra`!s+$!w#+!zt&l!#b~&<O2S5mO3!yP$_!t@hd!sr$l!sr3!s[G!tO'S5nO8!s$1S5oO8Q3wQ3z!#cb$!#cV$!#cM$i2O4__x1pB012Oi2P4__x2!s4$Pi2Q4__x3!s4$Qi2R4__x4!s4$Ri2S4__x5!s4$Si2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$WQ1!#9P<4`g02P^S5p!#:9$S5q!#:h$!'7n$2^Q1ef9O2f4!#=W,27Q3hf!wo$r!#M7$!#6a$sQ!s%+!sj%9Q!#zW&1_f9!x<$f8O2Q27f8f:!s/%9f:!#SM0!s+P12O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$WS5tf0!#=v-4!u@$u!#QA'`p+03Np+03Mp+03OQ2DQ!sE&S5vp+03SQ5u!#m-+f6fhp+01\p!#tz&]p!#xL&kp+02np+02oOB!#i+$Q27!sb,!tS,0O2S5wO2ei2X3H34!sS$Xi2Y3H33!s3$Yi2Z3H32!s3$Zi2[3H31!s3$[i2\3H30!s3$\i2]3H29!s3$]i2^3H28!s3$^i2_3H27!s3$_i2`3H26!s3$`i2a3H25!s3$ai2b3H2!tP%bi2c3H2!tP%ci2d3H2!tP%di2e3H2!tP%ei2f3H2!tP%fi2g3H1!tP%gi2h3H1!tP%hi2i3H1!tP%ii2j3H1!tP%ji2k3H1!tP%ki2l3H1!tP%li2m3H1!tP%mi2n3H1!tP%ni2o3H1!tP%oi2p3H1!tP%pi2q2H!tO%qi2r2H!tN%ri2s2H!tM%si2t2H!tL%ti2u2H!tK%ui2v2H!tJ%vi2w2H!tI%wi2x2H!tH%xi2y2H!tG%yi2z2H!tF%zi2{1H!s1${i2|7__sat7!t>%|i2}!s7&!t[%}i2~!s7&!tx%~i30!s7%8!su$30i31!s7&!t:$31i32!s7&!tW$32i33!s7&!tt$33i34!s7&!u9$34i35!s7&!uV$35i36!s7&!us$36i37!s7&!tx$37i38!s7&!tx$38i39!s7&!tx$39i3:!s7%9!tx%:i3;3z7!sw%;i3<3H!s3&<i3=5cstr!sO%=i3>4cstr!s4$>i3?3RL!sA%?O;!$+k-p!#v8%O2S5xQ3!$\x$Q1_Q3TQ1`O2S5y!sI$O!$+G+5xg01VLS5!$K\'Q5z!#LI%{!sS+O2!t53W!t5&|!t5+!t&%W!t&/|Q!s}'!sr%!sC%3!$@~~!$@~k5Q2vg02Q;S5}Q3EO2S5~O1S60Q60!sG&!'Qr-Q!$AQ&Q3?g02QYS61Q1AQ!s+@g02RF!$?U$62g02S3S63Q1AfNO2Q62O4Q!s5%T!s51XO2S64!so'2!s<%p+03<!sN&S65!sS'p+03NO2S66!tM1!s\-@!s\+7!s;%!$>h&EO2S68O2S69!s]68!s]+:O4!t=/PO2S6;!uj7!sd&fR!uF0p+03HO2S6<!t46:!t4+=!uv+ZO2S6>!uF<>!sY+?!sW&VO2S6@!tT3P!sN&!#L9&C!ws=!sY'S!u/4IO2S6!tT7;!tT+B!sV/MO2S6C!u2<?!s\+D!tA&WO2S6E!tW3Q!u2-!sd,OO2S6F!u7>p+03A!t1+GQ!xG89!sG+H!w9+YO2S6I!sz<=!sY+J!sW&UO2S6K!u,3O!w90O4p+01BQ3B!yM%1p+01AQ3CfMQ!$HC'Q3?!w^=!t]6f6!tZ+L!s8&!{},M!s8&AO2S6NQ!|5%!|$+!{e&f@O2S6OQ!{>'!{1@!z^,PQ6<Q!zd-CO2S6Q!sV'!zI'>O2S6R!sl3!|Z,S!zLN!yy,TQ6AQ!z#%!s^+!yW'?O2S6U!sb3!xS,V!u\%!yM2G!sN%!$mm&2SUS6WO2O2S6XQ!y/-BO2S6Y!s\'!xl'=O2S6Z!tB37!tB+[!xo'f5!xl,f4Q3Cf3Q!$N-44!#6^'13g02TeS6\!#~E'g00i2S6]Q3oQ13Q2x!s/&3vg02V3S6^!sQ+Q6]Q1BQ10O1!sQ&!s4-63Q10p+01T!#a&$UO4O3S6_Q1ZQ5~Q2xQ5}Q3Eg02W@S6`!$UG13UO4S6aO1S6b!$?$'!st$Q!$OJ+g02W^O2S6c!w:$!$n+,Q6_O4O3O5!$V5%YDS6dQ1_Q6a!sc'O2O1O5S6eQ!us-Q!uT-!tT$Q1OQ5~f1!$o11!uD%O5!u+/Q6eO4S6fO5!w/&GQ27Q6aQ6!$D<%6f!tP&!#n6%2Q2GQ5}g00JCS6gQ5}f0Q22Q5~!s<%hUS6hQ!#;u&6if2!va%j!t%&!vP2WO4S6kg02ZPS6lf1!$Gi$IQ!s2%!tx1!uh/!xX6Q!xSTVO!tR'O3S6m!xS2Q6`Q6kO1!x80VQ!w~7m!w~,Q!wy&k!wy1O4O!#{n-120Q2Gg02ZnS6nQ5}!va+Q6if1O4S6oO2S6p!{Y$P!$3M$S6qQ!$Vp+p+01S!$;Q+!s1&f0p+03RO3O3f!$R@%!$MD&!sW$O!$MG%3T!$U{&!$F<43Q6e!$T#-3O2S6rQ!$T#'3p!#wE$!#f/&OO2S6s!$T%-3!$Fj/!$VY/S6tO4S6u!t,$!$Fs%!sw$0!z?-g02[J!$@hS3X!$?>C6vO1S6wQ6!#yQ%6WQ6v!#5$$x!#3d&K!s<$WO3S6y!uk$!$Jy+3S!v|&Q6sQ!$Jj$lO1p+03Qf3O5!xA%[gS6z!x8$og02\RS6{g02]_S6|p+02nQ6b!y&$!wD%>Q5}!z-$>Q1BQ5}O1!s-+3>g02_>S6}Q6}!tl'LQ!sm$31Q!#4,4X!$7a%6~g02`MS70g02ajS71!s['f2O2f1O2!$:x$!uh+g02cKS72Q1K!z#$73!tS%Q1Kf1!$q:$p+02bO2S74Q!sN$g02d^S75!s}$O1O2i3@2own10113@00021012M00O!$?r$GQ!$}#%p+0!$ne%!tI'f9S76Q1Kf2f1O3S77Q!s5$Q!t'%3O1f1O3!#Y<&i3A1ipB113A!|`%!$Yk$pB013@!s6&0!#K#%6Q16!s/$KQ1K!s/,!ul&B!'sv%2gLS78!#62%4!#622X!~3$!|j%!zf$UO3g02hYS79Q6~!x6$63Q16f2O2S7:!vt-f1Q1_g00K6S7;!{l$2JO2O3S7<Q2GQ6g!s\$f3O3S7=!{_%!$_I%[O2S7>Q1_Q!s_%g00LdS7?f!$:C%S7@!t4$BQ2ip-0Q2j!tY$!uk,!uY0Q!uT+6!uT3Z!uT-!w4$WO3f!uI,!xz$A!uI/2!tc&0!uD&S7BO3S7C!uG,0f5O3S7D!uD&2!yU,cO2S7EO!si/7?f0!zq$7FO!$_2&3B4blkW!x@$!$>?'f0!$%n$7Gi3C2b!y~%2K!y~$113C00!v_$lQ7GQ2dO2S7HQ!#Qd1o!$FN$1!#:v$7>!#\L$!#R5&cQ7GO1S7I!s]230!s]0!wf$74O2S7J!#4d$!#RI+!ud%[!sS%S7K!t5$Jf!uN&!#a;&!#5z&6f1Q!$T6$op!#^5&j!|'$p+02ip+02`p+02h!|A%g!$Sv%nf1p+02_!$T/'!s7&^!$T-$f!tp%!$T,$]!sF$!tK$+02eO>!#7J-6!tI$Q!$T'$mf1Q3eQ!$RB$cp+02lO6O4Q7I!yj$M!$tZ%!s`%8f2!$f|/7E!$f|4!w|$Mg02j6S7LQ1DQ2gp+02b!sQ$3Q!s:2!u1$O3O3O2i3D3wb'!xm$D!vU'!y3'!s$/i3E2W!sN%EO2i3F2NS!s4$FO2i3G4blk!s6%G!sd7!s$7i3H2NL!sZ$HO2i3I2nb!s4$I!#3_%3!s-&4O2i3J4fc'0!sF$JO2i3K4FR!s6&KO2i3L4t6!s6&LO2i3M4t5!s6&MO2i3N4t4!s6&NO2i3O4t3!s6&OO2i3P4a7!s6&PO2i3Q4a!sv'QO2i3R4a!sv'RO2i3S4a!sv'SO2i3T4a!sv'TO2i3U4a2!s6&UO2i3V2a1!s4$VO2i3W4t!sD'WO2i3X4t1!s6&XO2i3Y4t0!s6&YO2f0!|i0Y!%#e$!#[L0YO!|%/p+02Z!sM%!#[V0ZO2O2g02jUS7Mp!$G?$VQ3OQ1TQ2}O1S7N!#|P&!#|K&!#yx&!#yp&!#r,F3u!#nx&!#n'9!$9i&VO2f!#bt$IS7O!tIhrQ1KQ7NO2S7P!tTI7N!tT,!#<,&7p+02\!|w$!%:7$!vr$\!#_j$7QO!#4x&7Q3O!#4]$If1Q1_Q3O!tK&RO2O2S7Sp+01]f2f1g00h;S7TQ3V!#:>$h!sh,!su$If2Q!s]'U!sB'P!sB,1_Q3P!$Q0$7V!sM%WO2S7Xg02l6S7YQ7UQ7Wf0!~:$3i3Z2H!|a%ZQ2cQ7SO1epB012Ni3[1a!s@$[O7!yL0[!ys&O!#7_%R!s;$!ue$!yG%\!yG$PQ44Q!wwo!uL%Z!wwI44!ww:]!ww3]!ww&[!ww/P!ww,!vf'\p+01^f2f1Q!wg,7XQ7T!vr1!vl-\!vl+!vg27QQ3P!v]&V!vQ$!}'%0dGS7]!sK'[!}w2]!tW%^!#;X+7[!}s2!sI&_!sI0!wp1!sI&`!sF-!tY0!sF&aO2S7bO2S7cf3Q7]Q7_Q7bf2!s1$`Q7af1f0!#Xf%!$oT$7^Q7cO2O1S7deQ7d!#:?+WQ3OQ1^!#;4-W!{o&1`O2S7eQ!+0y0!%'j-!$l%$3GO1!+1L7!#QI/!sQ4!+1O/!tK5eO2S7f!$||21h!$W>4!t%0!+196!#=,/!$_k$o!$_^=!sv&H!sv%S7!%9G$!%Ot&XQ3P!#=i+!%Nv&Q!%Nq'23Q7gO4!z1$!#=}/O2i3\4rest!z0$!ym$!#lL~!#lLn!#l4F!#_f<!#_r1K!#g9,f[O2S7h!s8/_O2S7i!#^J1p+03C!#^M&7j!#fC-UO2S7k!#a$7!y,%!s\'lQ69Q6D!#g%0WO2S7m!tx:I!s`&nQ6FQ6G!tq+!}7$o!tA<E!tA+p!sW&]O2S7q!sQ-E!#fU,!#cBB>!ss&r!#e1,!t<-B!t<+s!uO/TO2S7t!tr<F!s\+u!tr&^O2S7v!sQ-4!tr+!s],VO2S7w!tw:<!sx&x!w/$7!vM+`O2S7y!tY<D!tY+z!sW&\O2S7{!sQ-@!vM-!#i|$I!#d6%W!#i|$HQ3CfT!#i|IMQ6NQ!y[$!yN+7lQ6O!y3'!x~3P!xm,!#hn&7pQ6RQ!#hLATQ6;Q!w\$!wO+7uQ6UQ!#gj%!vg27xQ6X!vV&!#gH&7zQ6ZQ!#f~5W!#f~J!#aBu[!#aB$\O4O3S7|!#aB5!#Yc1\O4S7}O1S7~!#aX/[!#aX67|!#aX37}!#aX-S80O5S81!#fV>\!#fV:\!#fV581O4S82!#fV07}Q82!#<k$8!#T5$}!#fV1Q!#f#:^O4S83Q!#ez~!#ez7]O!tM'O3S84!w^683!#ez1]!wH784!wH483!wH15!#e}9Q!#e]$!#eT3Z!#aN+Z!#eT-Y!#eT:Z!#eT'[!#eT>8!%:U%!#eJ38!#eJ+VO2S86!t1%!#d{5!|E&!#c[$!#cM4Z!tu&Q86!#cM$33!#cM$X!#cM%Q!#cH&Q6{!#ar%5Q7~!#c>JQ!#c978!|T6_O4S87O1O2S88Q70Q!#c2'8!#c29Q!#b{9iO2S89!#b{$!#aq%8O1O2!#bpHhO!#bp'Q!#b_1:!#b_0!#bZmQ!#bU<_!#bU2\O3Q79Q88!wH$!#bF&!#b$$!#at$!#aJ488!#aJVaO4S8:!#aM0^!#aM%!#aC&!#a#$!#`s6jO2S8;O2Q!#``+!v>$BO2Q7G!#`E8!#`:336!#M;$8<!#`=/36!#4W&!#`547!sX&=!#`8/89O2S8!sb$!%Qh%hQ!#`#$8>!#`#C36p!#_p%31!y:$p+03!#_s$p+02o!yP%n!#_n$35f!#]\&!s71e!#`#$m!#`#-d!sF$O!#`#%l!#`#436!#`#$34!#`#-!$h/$!#`#L8;!#`#:!#_f/i!#_z5i!#_z$m!#_z$!x0$!#_s?!sH$E!s-&F!s-&!#__K!sT$H!s-&!#_S5!s>$J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&YO2fP!w$&Y!#Ph&S8?!w>,ZQ!#P`FJ!#P`LJ!#P`BZQ!#PUOJ!#PUq!$Z\$1S8@!sy$!#PU&[!#PUD8@!#PU8!w0$!#PM&!u]+[!vwHK!vwMK!vwC[!vw<!ub&!v]gL!v]'A!v]0\!v]FA!v]CQ3!#T&~!#T&~!#T&Q7nQ7i!#Sj-cO2S8BQ7l!#OB-YO2S8!$;q<K!#Ne&8DQ69Q7j!#P$0[O2S8E!tQ72Q7q!s`&F!sV,SO2S8GQ7p!tc+eO2S8H!tN4A!sb&IQ!#Sy+2Q!#V2%S8JO4S8KO!#SND7v!sX&LQ7tQ7uO4S8M!t^,XO2S8N!ut<J!ut+O!t}&bO2S8P!t--{!sG&QO4S8R!v:/ZO2S8S!te9!sK+L!t0+T!v~$zO4S8U!t;&dO2S8V!s\&7xQ7yQ7r!#Rn-M!#O~%[!#Rn$LQ3CfX!#RnOlO4Q!xm+8DQ6O!xR'!xE3PQ!x#+!#Rn&8I!#RnG!w?&Q!w/+8O!#Rn,!vA28TQ6X!u~$!#Rn,x!#Rn9[!#Rn~!#RnA_!#N6$`!#N6$W!#RnD`O4S8XO1S8Y!#NL/_!#NL7W!#NL4X!$:C18Z!#Rk>`!#Rk:`!#Rk6ZO4S8[!#Rk08XQ8!%;{%8[!tP&!#RkIbO4S8\!#Rk~!#Rk8aO!tM'O3S8]!#Rk6\O1S8^!wH0a!wH&S8_!wK1]!wK,S8`!wN'\!#Rt0aO5S8!ug$cO!#RzL^!#P{+^!#Rz-]!#Rz:^!#Rz'_!#Rz?Z!#Rz9<Q4w!#Rm;;!#Rm@^!th&Q4w!#Rm%7!#Rm$\!#Rm<9Q8Y!#Rm`<!|S6cO4S8dO1S8eO2S8f!#Rp/<!#RpQmO2S8g!#Rp/<!#RpLlO!#Rp;>!#Rp8S8h!#?p$!#Rsz!v<$i!#Rv0`!#Rv%fO1S8j!#RyL!sV$k!td,2!#R|IeO4S8l!#R|0b!#R|KnO2S8m!#R|%S8n!#Lm,!#S#P:!#RM%of1O2S8p!#S&+:O2O2S8!}G$!#S,4;!s^&r!s^%s!#S0+gO2S8t!sJ$O!#S00t!#S00S8!|o$!#S32:!z1$p+035!yU$p+034p!$kR%33!~]%2!#Rz%9!#Rz$j!#S3'!s7&i!%Z&$1!#S3-h!sF$!tN$+030O>S8v!#S63:!#S6%8!#S6-np!~%$6S8w!#S9Km!#S92S8x!#S<7m!#S<5m!#3=$!|&$S8y!xH&!#S?~!#S?~!#S?f0!w-&]!#O0GM!#O0LM!#O0B^!#S%PN!#S%qO!#OJ&z!sy$!#OJ&_!#OJEz!#OJC!u[+_!#Qe<z!uAlP!uA'{!uA0`!uAF{!uAAQ3!#Qc~!#Qc~!#QcQ8FQ8B!#Qc-gO2S8|Q8D!#Mi-]O2S8}!se12Q6F!#MY%~Q69Q7lO4S90!s]/_O2S91!tJ72Q7o!sc%92Q7mQ8IO4S9!#E#$AfiO2S94!t=4C!sX&5Q!#Qo+2!#Sr&S96O4S97O4O4S98!#QUA8P!s[&9Q8NQ8OO4S9:!u/,\O2S9;!tO46!s[&<!tv&fO2S9=!tY-y!sG&>O4S9?O4S9@!s{,^O2S9!t^:6;!s`&B!vi$xO4S9C!t4&hO2S9D!sR&8TQ8VQ8LO4S9E!#QG+Q!#NW%_!#QG$PQ3Cf\!#NZ+S9F!#QJD!xa$!xT+8~Q6O!xC$O4Q!x33P!wz'!#QJ+95!#QJG!w4&Q!v|+9<!#QJ,!v=29BQ6X!v+&G!#QM+8T!#QM9_!#QM~!#QMAc!#>D$dO4O3S9H!#QMDdO4S9IO1S9J!#M'/c!#M'&9K!#M'/9H!#QP39I!#M$/9LO5S9M!#QS>d!#QS:!t\$N!#QV39MO4S9OO5O3S9PQ!#QY'9IQ9!$;S%9O!tY&!#QY&S9QQ!#Q\@fO4S9R!#Q\~!#Q\8!%1F$3f!wj%S!wj69RO1S9T!wW0e!wW+U!wW1S!wW5R!wW,S9VO1S9WO5S9XO4S9YO!#Q\1S9ZQ!#Q_<b!#Om+b!#Q_-aO3O3S9[!#Qb6b!#Qb'cO1O3S9\Q!#Qe99M!#Qe9@Q4~!#Qe;?!#Qe@b!tn&S9]Q4~!#Qh%;!#EQ$`!#Qh<=Q9JO2S9^!u&%_Q!#QnY@!|t6gO4S9`O1S9aO2S9b!#Qn/@!#QnP3!xD$c!#Qn/@!#QnK!$YH%!#Qn7B!#}`RS9d!v8$!#Qna!v<$e!#Qn0d!#Qn$9bO!#}f&S9fQ!#QnC9b!#}iViO4S9g!#Qk0f!#QkJ32O2S9h!#}iLS9iQ!#Qk7>!#Q3$9jf!xQ$k!#Qk+>!#5$$lQ!#Qk7?!s^&m!s^%n!#Qk'9cO2S9o!sJ$O!#Qk/9o!#Qk19!$oq$!#Qk1!tK$!|G$9p!#}s%38p!$_:%37!yh%6!#QZ%=!#QZ$n!#Qk'!s7&m!#Qk$5!#Qk-l!sF$O!#Qk%4O>S9q!#Qk3>!#Qk%<!#Qk,3!sW$;O6S9r!#QkJ9h!#Qk39s!#Qk631!#Qk431!#3@$5!#5G$t!xK&!#Qk~!#Qk~!#Qkna!#PQPQ!#PQqS!#N6%9u!sy$!#N6&c!#N6D9u!#N6E!t_UT!t_'v!t_0d!t_Fv!t_?Q3!#Om~!#Om~!#OmQ92Q8|!#Om-kO2S9wQ8~!#O6-aO2S9x!se12Q8G!#L&%yQ69Q8DO4S9z!s]/cO2S9{!tJ72Q8H!sc&|Q8EQ95O4S9}!tR&mO2S9~!sX3!s}+!%84&S:0Q!#P<+2!#R-&S:1O4S:!s0$3!#zNC9=!s[&4Q9;Q9<O4S:5!t:,`O2S:!%>c<!%=I&S:!%5|&jO2S:8!tc-V!sG&9O4S::O4S:;!sf,bO2S:<!th97t!s`&=!v}$TO4S:>!t4&lO2S:!xJ'9BQ9DQ9!t/$@!#P%+U!#M3%c!#P%$TQ3Cf`!#P%,:A!#P%E~O4Q!xh+9yQ6O!xW$O4Q!xG3P!x6'!#P%+:0!#P%G!w>&Q!w-+:7!#P%,!v=2:=Q6X!v+&B!#P%+9B!#P%9c!#P%~!#P%Ag!#<Z$hO4O3S:C!#P%DhO4S:DO1S:E!#KP/g!#zP6:C!#KM3:D!#O~/:FO5S:G!#O~>h!#O~:!tY$H!#O~3:GO4S:I!#zV0:DQ:I!#O{$:I!tV&!#zVIjO4S:J!#Ox~!#Ox8iO!tM'O3S:K!wa6:JO1S:L!wN0i!wN8K!wN5J!wN1MO5S:NO4S:OO!#zPLf!#Mw+f!#Oo-e!#zP:f!#Ol'g!#zP>:G!#Oi9!%sy,bO2S:P!#Ov;C!#Ov@f!tu&Q:P!#Os%?!#CY$d!#Os<AQ:EO2S:Q!#z`^D!|c6kO4S:RO1S:SO2S:T!#Op/D!#OpQ5O2S:U!#Op/D!#OpL4O!#Op;F!$NR~!$NR:!v9$V!#Om0h!#Om$:TO!$NUL:T!#OjVmO4S:W!#Oj0j!#OjK6O2S:X!$NUbB!#O/$:Yf1O2S:Z!#Og+BO!$NX;C!s[&[!s[%\!#Od':UO2S:!{W$CO!#Od/:]!$N[DBp!#zI%!&Tt$4p+03<p+03!$+`$!yY%:!#OP%Af!|_$2!#Oa'!s7&!&|{$39!#Oa,!#PS$!yc%+038!$N[5B!#O^%@!#O^-!s@$?!$N[L:X!$N[F35!#OX55!~}%9!$N[~!$N[&S:^!sW&!#OX~!#OXe!#LzQV!#Lz%:!'7]$!#Lz&f!#LzD:_!#Lz8!tN-nQ1Df1O2!tUEW!tU'`!tU0g!tUF`!'Fh73!#NI~!#NI~!#NIR|Q9w!#NI-oO2S:aQ9y!#Mj-eO2S:b!se12Q7m!#JJ%cQ69Q8~O4S:d!s]/gO2S:e!tJ72Q9!$sI$S:fQ91Q:0O4S:g!tR&qO2S:h!t=4k!sX&iQ!#Nf+!#PX'S:jO4S:kO!$IdD:8!sX&lQ:6Q:7O4S:m!u+,dO2S:n!tL4!vD%S:o!ts&nO2S:p!uG-D!sG&qO4S:r!u~/fO2S:s!t[98N!s]&tQ69Q9BO4S:!$vu&pO2S:!$vu&:=Q:?Q:4O4S:w!#N/+Y!#K9%g!#N/$XQ3Cfd!#N/-x!#N/D!x[$!xN+:cQ6O!x=$O4Q!x,3P!wt,y!#N2,i!#N2G!w4&Q!v|+:o!#N2-!v@1:tQ6X!v/&z!#N2+:=!#N29g!#N2~!#N2Ak!#;'$l!#IO${!#N2DlO4S:|O1S:}!#Ib/k!#Ib7{!#Ib4|!#Ib0~O5S;0!#N2>l!#N2:lO4S;1!#N23;0O4S;!$uO1:|Q;2!#N2$;2!tV&!#N2InO4S;!$uO~!$uO9mO!tM'O3S;!$uO6;3O1S;5!wN0m!wN7;4!wN4;!$uR0;6O5S;7O4S;8O!#N2Lj!#L3+j!#N2-i!#N2:j!#N2'k!#N2>;0!#N29H!#N2+fO2S;9!#N2;G!#N2@j!tu&Q;9!#N2%C!#B3$h!#N2<EQ:}O2S;:!#N2^H!|c6oO4S;;O1S;<O2S;=!#N2/H!#N2Q9O2S;>!#N2/H!#N2L!''6$!#N27J!#N2~!#N2:!v9$?!#N20l!#N2$;=!#N2M;=!#N2U41O4S;@!#N20n!#N2K:O2S;A!#N2bF!#MU$;Bf1O2S;C!#N2+FO!#N2;G!%Vs'S;!th'1Q;>O2S;E!sG$O!#N//;E!#N/DFp!#ve&Ap!#ve%3!}@$7p+03?!yV%>!#Mv%E!#Mv$6!#N/'!s7&5!#N/$=!#N/-4!sF$O!#N/%<!#N/5F!#N/%D!#N/-:p!}l$!#N/K;A!#N/G9!#N/59!~z%=!#N/~!#N/';!sW'!#N/~!#N/e!#LY,3!#LYFY!#v],!#LV&j!#LVD!sr8Z!sr&4f4!#Lp3!{q22!|N&GQ24!#>@$1_Q24!%I@$;H!sI$O!|W&!s^%;G!%mQ0!'-E-!'Oy1!'1i$c!%mLA;I!tG+;I!&5-$;J!tG:!'=+&_Q1Y!%S}$;K!sQ-!sN'20!uB,0!%Py$;L!sN+!sR$!w$%TQ1YQ1^O4fD!v504!v5&M!v5+!v&%4!zB%N!ve35!sV&OQ!uD'!u9%5!u92O!u9+!u-%5!u-/O!u-+!t{%!'FM'S;P!sj,8<!t226!sI%Q!sI0!t516!t5-8<!t526!t3'R!v3&X!v3+!%\v/38!u[&S!tO28!se%T!v339!sV&U!t\29!uk/U!t\29!t\'V!uF-o!sh2!$Zd$;W!sF,!sk1!sF&X!uG&\!uG:<!to&Y!t,2<!se%Z!sS0=!sS&[!t:2=!sS%\g01J3S;]Q1SQ!'9p33>Q9j!'9f6p+01P!%lZ$;^!{i$^!%n_$;_O!'9l&S;`fwf!-\n$^fMfZf^Q!'2;0fAO2S;a!#3l>!#HQ,p+03g!$>k&`!#Fh0bO5O4O1S;cO2S;dO2S;eO!'tZ&41Q;aO1S;f!'+'2;dO1S;!%RU%S;hQ!'2J>48Q;aQ;f!'/l%;fO2Q;eQ!'0}$;gO2Q!'0x6Q!'0s0Q!'0n'4=Q;dQ;g!su'g!'0c$f=O4Q;hQ!'5]4fO2S;i!'5]Ah!#74$S;jO2S;k!uz0iO1S;l!uz4jO1S;m!x}%nO3S;o!u}DiQ;l!u-'lO2Q;k!u}'m!u}WjQ;m!su'm!'3b+eO4Q;oQ!'3]=i!ud'pO!'38,;pO1S;qO2!sa;!yl3jQ:M!yW'rO2S;s!su0sO1S;t!su,DfEO2S;u!sK0uO1S;vO!'4|0!wK$w!sN0wO1S;xO2Q!'4zIm!uY'yO1S;zO2S;{O!'5$0!s7$!xU&3!s7'S;|Q;{!'5$,;{Q!'5$,;|Q!'5$Rn!tX'}O1S;~O2S<0O2S<1!tG$!uDE!w<3o!#Ql&;!~&0<2!wQ%O2S<3O1S<4O2S<5!uj2!s7$!uj/<5O2S<6Q<5!uj-<5!uj/<6!ujP!t~240!t~&!#ON040O4S<7!u918!u9'!u=%9O2S<:!tz$!&q='!y%&59O2!'-N+5?O!#TT+00!'/[%3H!&sc%!'/[%3HO2S<;!'/^13J!&uB/!sg'IQ4KQ4OQ4PQ4QQ4RQ4SQ!'4y&p!&Hr%!'3X&p!&CK%!%o[%!#La&BO2S<<!t#3!'3d+p+03C!'3f2!'3c0!sq'CO2S<=!sq-!sP$UQ4VQ4WQ4XQ4YQ4ZQ4[Q!'4,&3U!us2UO!'2P23W!#B]$<>!v\4!&Zq+!wJ$?!&~X%!sb$<?O!'4084;O2S<@!'$Z/!wV0V!t>&A!td,V!td5X!sL&!v]$C!sm/S<D!sp%1i!xz-!$&r%!'4L-!#_k$1eO2S<E!tY3_!#ZK%!&x\-!sW&!&xQ+!sh/FO2Q<EO!&|;1!sE&!&xM1p+01l!s^&GO2S<HQ2IQ<G!s9$!tX'!&|>$!sN&!&xD1!#]N$!sg%!#BU%<I!&|>5!sK&!&x;-p!'r5$!sa$J!&|A3!sA&!'4+2o!sW&!uy$o!&|D3!sF+LeQ<L!'#m%^!&}3%!'#m,_Q!'#m1_!x4&MO!''N&!s8'N!vh3!s@&!'#}5`!sY&!'=G%<O!}a0!'#}%!sK%!'#}5!+/Q$S<!%p0%<P!'#}6!+/v%!'#}1b!sa&Q!'$$4b!sW2!t:%c!sW&R!s3$!ve4!sF+SeQ<S!'$'-4HO2S<T!'/j%!'3J24IO2S<UQ!'3J-<U!'/~$<V!vy$!s6,W!vw0!s>'!'3P:4JO2S<!%1\$S<Y!w$&Y!}t0Q4fQ!sI&Q!'3E94KO2S<Z!sm&!%2a%<[!'$'3!sI&!'3E74LO2S<\!sj&]!'$-1!s?&!'3H74MO2S<^!s`&_Q<^!wA1Q!sB+`eQ<`!z~&k!wS&a!{%0l!{%3l!sM&b!{%+!s8'c!w0,S<d!{+&!sC'e!{/6m!sB&f!w,&f!{/0S<g!{2&!sN'h!{56!+1l$S<i!w&&i!w&0S<j!{8&!sN'k!{;3!'>l$S<l!w#-S<m!{>&!sD'n!{A24!'>C$S<o!#=L$!s_+p!{D+!sI+qeS<rQ<q!w-&!sy's!w-/4!'?r2!sd+tO2Q<o!vy/u!vy%!sH+v!vy54!'?f%<w!vy&w!vy2x!vy%!sN+y!vy54!'?a%<!%|}%<z!vy2{!vy%!sN+|!vy24!'?O$S<}!vy0~!vy%!sD'=0!vy3!'?S%=1!s3$!s_+=2!vy,!sI'3eS=4Q=3!#3B/YO2S=5!#:i0!sD,ZO2S=6!#:t-Q=6!#7u$=7!#3B$!s6+8!#3B0!s>&!'4J:4[O2S=!'5-%=:!w@%=:!#;'2Q!sI&!'4G:4\O2S=!'59%=<!wC%=<!#3B3!sI&!'4G74]O2S==!sj&>!#3B1!s?&!'4J74^O2S=?!s`&@Q=?!#3B1!sB+AeQ=AQ!#NQ%!&/81!'0r-2O2f1!'0o,=B!&/O'!'0A:1MnS=C!'#Z[dQ3uO3S=DQ!'cU'1!y'$EO!&}|%=F!soG=EQ7P!'$0%!'-O&O7S=G!'$5B!u2^_!s/&!'%\%JO2S=HQ!'1M$!uA&!$o>'=I!sM'!z8$JO3O3S=KO3S=L!uq,3!uq$M!u6&!'1JG!|2$N!'%O/O7S=O!'-2f!vg'S=P!su'g01EOS=Q!vjr=EQ=IO3S=R!x00Q=FO7Q!t<n!t-&!x-'=HO3S=S!w6H!tw&SQ=JO3S=TQ3tQ!zd+O7g01O\!se7O5S=UO7O7!',y$!&8H:pB012O!s+$PQ!#vT%!#`\%f!&JS$S=V!#a-,f0O2O2S=W!sM,2!'~^$!'~I&3Z!#rd$S=X!#O?$f!s3$YQ2!#c}+!/=z&!zc&Zf3!sb%1_f3!tC&[!tC$O!#g<,=ZQ1_f4!{X&!+Q%'Q=!'|K$S=]!sY'4MO!#M_1!s++!'+b'!%E6$Op+04=fpp+02Gp+03@O!&~G$!#uc,=Zp+04!#6d%1_!s3$!ts$!tp9p+02N!ts&^!ts,!#c6$!tp1e!t9$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!sz%!'p2$g!s+$!'oW$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!'p\$q!s+$r!s+$s!s+$!'pe$u!s+$v!s+$w!s+$x!s+$y!s+$!yx%{!s+$}!s+$~pB21!',t$!'-/$!'-B$!'-U$!'-h$3!'$&$!&~q$!'#l$!'#a$!'#V$:i3]!'#V%!sg%]i3^!s7&!sr%^i3_!s7&!s}%_i3`3z!'&Z$3`i3a3H!s3&!vU$3;!s+$<i3b5cstr!sl%bi3c!s5$!t4%!vs$3=!s+$>!s+$?!s+%!{/341!'GR'!{4$_p!&wa%27Q9j!#9N%`!y>0_Q;!y1&;_!sG&a!y+,!t/5g01P\S=bQ1^O1O1S=cO2S=d!t7'!t+2d!t+%!sy/g01QeS=eQ;`Q1YQ=cO3eO:i3d3_H!&MV$di3e2S!&Bg$e!&f%$n211100001012!s/$!#Yc%{i3f3_H!&M_$f!sSEg2_H!sR$g!sR=!#nB%S!#nB&!u{/p!']%$!~v$f!#sq13!}92f!#q+1!sF5!#o'0!sF&!sC'!#ns0!sC$O!#u^+UQ!/L|&!%Do8!#bP1]!#`P73]O4!%\T1=g!%EHD!sJ,!%EA-fE!u2&;O!v725!#7'$hQ2GQ;QQ;RO2S=i!v$,8=!vH27!sW%j!sI0!vK17!vK-8=!vK2!+7,$2S=k!vL&Y!vLQa!vL9aO4S=l!#8}-mO1S=nO5S=o!vUF!/P~7!#u8';U!u|29!u:%p!vU$WQ;XO2S=q!v2-r!v22;!sW%r!sF,!v51!sF&s!v3&]!v3Qe!v39eO4S=t!v3/uO1S=vO5S=w!v3Fw!v3A[!uZ2!#wc$=x!sF&9j!uZ2!%&X$=yQ!#w~:?Q9m!#w~:Q!#;s%zQ1_Q=z!#=c%{!#w~+=|fxf`!vVQhQ:FO5S=}!v'F}!v'5S=~fJf[f_!#y82BO2S>0!#y8>!su$1O2S>!s'$2!#ui->0O1S>3!#l|2>1O1S>4!|N$3S>5!#ufB>0Q>3!#to%>3O2Q>2!#uf%>4O!#ufT>1Q>!+&^&!tT$BO<f>O4Q>5!#xe5gO2S>6!ux&;pO2S>7!uZ06O1S>8!uZ0;q!uR'9!uRD6Q>8!t['8O2Q>7!#x:&q!uRV;pQ;q!#x:&q!#x:+fO4Q>9!#x:>j!x5':!#vN->:O1S>;O!#x:Kk!$K:&R!#qi/><!#s|'>=!t/0=O1S>>!t/,DfFO2S>!+-G/>?O1S>@O!#xL0kO2S>A!sN0AO1S>BO!#xL&<0O!#u,10!#t\+1Q<0!#tz-0!#tz/1!#wfSo!#tA,>CO2S>DQ!#w`'<9!tX39!t:,:Q<9!tX/9!tX0:!#vT_1!#vT81O4S>E!wi1F!#vT/>GO2S>HQ!#vT%!#YQ%!w1%5!y#$!+/d,!'fZ%!#r+7!$6{$Q!#r%'IO!#r%3K!#_r/!sd'!#vYBAO!#vY0BO2S>!+/t&!#u\/!su$!#vO0D!#vOHDO2S>J!sq-!#vO><AQ<D!#ul/:O2S>K!#ul->KO!#ul9<O2S>L!#ul<!#w+%>M!uh,W!vi5Y!sL&N!sj1S>O!#ui%j!x7-!s6$!x9%<H!tA1_!#ti-!#uT,lQ!#uT1!#tL$O2Q<G!#uQ3l!#aT4<IO2S>PQ2IQ<I!#a?2!#t^-!#uD3!#ta%>Q!u4%>Q!#uD6!#tk2!tr%!#tK%>R!#uD4o!#a/3p+020!sW&S!s3$!#q]3!sF+TeQ>T!#i<%!#tL&!#mA,`!#mA2!#t2$O2Q<O!#u43!#tN&!#i0,!#tA$IQ<P!|/0!#ls%!#tA&!#lp3!#tD%>!+|3$Q>U!#u#6!#tN2!to%!#t-%>V!#u#4c!sW2!t:%d!sW&W!s3$!vH4!sF+XeQ>XQ4_!#su+!#tr&<XQ!#te/!%~O&Q<Y!#tW1X!#tW4!#sP$IQ<[!#t?4Z!#t?7!#sF&>!#Cx%>Y!#t24\!#t24!#s#&>Z!#s}2^!#s}=NO2S>!ti%S>\Q>[!#ga1!sB+]eQ>]!y_&!#s#%>^!yb0m!yb3m!yb+f!#or,>_!ye&!#s%%>`!yh1i!vN&!+7+0S>a!yk&!#rt%>b!yn6!#q^%>c!vX&c!#oe0>d!yq&!sN'e!yC,<t!#oX->f!#oX%!#qg%>g!sP-w!#:>$!sR+h!#oK+!#qR%>ieS>jQ>i!vO%!sl+k!#sF/1!vO2!sd+lO2Q<w!vR/m!#sF%!sH'n!vR1z!vR&z!vR2o!#s9%!#rM%>p!#s95!#r2%>q!vR&q!vR2r!#s9%!sN's!#s92!#r7%>!v_1u!v_&!sD'v!#s92!+&8$S>!vl$5!s_,x!vl,!sI'yeS>zQ>yQ4_!#r/+!#s+&=!+$@0=!+$@'=!+$51=!+$55!#qb$IQ=!+#r4=!+#r8!#qX&>!+~N%>{!#rD4!#qb24b!#q9'>|!#r72?!#8-3!}T,_O2S>!+<o%>~Q>}!}T3!sB&?0eQ?!+OL&!#r72!#qsCQ!#p+E!#m^C!#m1+Q!#m+s!#m2'!#p\%`O2S?1O3S?2!#p\&WO2S?3O3S?4!#mP0!#lu@DQ3tQ?!'vJ&!#mzp!tX%!#mlI!#m^$!tX0!#mCX=WQ=XQ!#lL2!$2`%?5!#lG&=[Q1!,1-+!sN$?5Q!#l3&=]!sD'!#l$LPp+04>!#l$$Hp+03A!#l$4?5p+04=!t3%!#l$$!$Pm$!t[7!#l$$O!#W3$?!+5i%1_Q?6!#l$%!tp/!#l$~!#l$~!#l$~!#l$5!s+$!u~$3!u~$3!u~$3!u~$!#kQ0!s+$!v2$!#k?JaQ41Q1wO1S?7O2S?8p!'al%27Q9m!wu$S?9!xS08Q=!$-$%={!sG&:O!#k=9!t,$=bQ=~O1O1S?;O2S?<!t2'!t#2<!t#%!st0=eQ=|Q1aQ?;O3eO:!#k+$!#j~H!#jwH!#jqIT!#^xP\Q80O5S?=!#^xD!sJ,!#a}-Q2GQ!$`I-;M!#e914!}21;M!#bL1!sF&!sC'!#bI0!#^d$!#kY+VQ1!%^]H!u]2^Q!&p9%1S?>!sx$!%^l/fF!#fN&<!#jv1!$a>$?!zL$=jQ=kO2S?@!uk$!$`%,;S!uK2!+y:-;S!uK2!+y1%S?A!uL&Z!uLZbQ8a!#W\'!uI3!#f]&8o!wW2!$`V$?B!uI$rQ=sO2S?C!uI$!$`'&;Y!u%2!$`K$?D!u#&^!u#ZfQ9W!wM'E!u&;=`!vf,!#h9$?!we'9m!tf2?!sF%G!#hY;@!#sW%@!#sW$?H!#hf:R!#8Y%IQ1_Q?I!#hf$?J!#hf+?Kfyfa!uoZi!#lG8iO4S?L!#\v/?!$[2&?N!v?3S?OfGf\f`!#hu2CO2S?P!#hu/?NO2S?QO2S?R!#f--?PO1S?S!#_22?QO1S?TO2S?UO2S?VO3S?W!#f<B?PQ?S!#eE%?SO2Q?R!#f<%?TO!#f<T?QQ?T!su'T!#hh%?O4S?XQ?W!#hk5hO2S?Y!un&>:O2S?Z!uc0YO1S?[!uc0>;!vu$3S?\!uUDYQ?[!t^'[O2Q?Z!#k?&;!uUV>:Q>;!#ib&;!#hk+gO4S?]Q?\!#hn>k!#ge%?^O1S?_Q!#K$$41Q!s7%`O2S?a!#htJlQ:~!#h_'?bO1S?c!sx-!s7$dO2S?e!#he+GO2S?fO1S?g!sQ-f!si%h!#hh/lO2S?iO1S?j!sQ-i!sQ%k!#g9%>!zs$l!~7$!#g<&>!,SF+>DQ>C!#g<,>C!#g<->D!#g<'S?m!#hqI40!#f^,?nO2S?oQ!#hq'>!uW$p!t^1G!t@,HQ>G!t^/G!t^0H!t^-q!#hwV2!#hw82O4S?r!#3#0s!#hw/?tO2S?uQ!#hw%!+Q6%?v!w@&5>O!$`P-B!#dF1?w!#e5%!$`,$S?xQ!#e5'JO!#e53L!#UY/!sj'y!#h{DBO2S?z!#h~/CO!$`Y&!#h0/!sx${!#h~2E!#h~2S?|!#i%8EO2S?}!sw-!sS$~!#i+;>MQ>OQ4DQ!$_9%S@!,[0&<@O!#hz9=O2S@1!#hz5S@2!vn&!$_E%@3!ug,X!vn5Z!vn7@4!#hz%!$^X%@5!sj+1k!x<%>P!sX16!#i$%!$^R%@7!#i'/m!#i'2m!#Wl&<I!#[N,@8!#i-%!$^W%@9!#Wt/>QO2S@:Q2IQ>Q!#Ww/S@;!#i4%!#hs%@<!#X#/<K!#=I$<K!#[D0@=!#i,%!#ho%@>!#i01!#h7&@?!#[D-@@!#[D$!sD+A!#i621!s?&B!s3$!s_,C!#i9+!sI'DeS@EQ@D!#b[%!$^I%@F!#b[/a!#b[2!#RP$O2Q<P!v_/G!#b[%!#Ro%@H!#_//!#h_$IQ>U!xd0S@I!#b[%!#i/%@J!#_//<R!v\&R!v\2K!#bN%!#i'%@L!#iD2!#hK%@M!v\0N!#iG%!sD'O!#iJ2e!s?&P!s3$!s_,Q!#iM+!sI'ReS@SQ@RQ4_!#hn&S@T!#iS,Z!#iS0Z!#iS'[!vV/UQ4c!sC'S@V!#iY/!#hw$IQ>!$^r0S@WQ4f!#iE'@X!#i_/<!,l6%<_!vR2YQ4i!#iC'@Z!#iZ/!#h\&@[!vN0\Q4j!sB,]!#i`8OO2S@!s}'_Q@!$^_'S@`!#_5%!sE+aeS@bQ@a!z1&!#hx%@c!z10n!z13n!z1+i!vY/!$^U&!#i/%@!$^U0!#hz$IQ>c!z12f!z1&!#hz%@g!z11o!v]&o!v]2h!#f,%!#hA%@i!yR,>!$^-/@j!#ex%!#gz%@!$^e,<z!#:x$!sR+l!#ek+!#gr%@meS@nQ@!+w$%!sl+o!#iY/2!#iY2!sd'pO2Q<z!vE/q!#iY%!sH'r!vE1!+vT%>!+vT0S@s!#iY%!#hm%@t!vE0=!'6u%=1!vE2u!vE&!#hm%@v!#iL2!#hJ%@w!vR0x!vR&!sD'y!#iL26!s?&!v_$6!s_,{!v_,!sI'|eS@}Q@|Q4_!#hj&S@~!#iO,;!#iO0!$[e%A0O2Q=<!vY-A1Q4c!sF,!#iX0!#hv$IQ>{!#8_0A3Q4f!#iD'A4!#8]/=@!vU&@!vU1A5Q4i!#iB'A6!#iY/!#h[&A7!vQ/A8!}S$!sB'9!#i_8`O2SA!$^u$SA;QA:!sf,<!}S&!sE+=eSA>QA=Q!#ie~!#ie~!#ieK5[O3SA?Q?3O3SA@!#iOSA?!#iOw!tX%!#iOO!tX0!#iOn!$mV$SAA!#iO-fO!#]f/AA!#iO/!sD%!#iOLQp+04?!#iO$Ip+03B!#iO4AAp+04!$P2%!#iO$!&Em%AB!t^7!#iR$!%:_%AC!s^'QAC!#W|$AD!tv1!#iU~!#iU~!#iU~!#iU~!#iU5fQ?7O2SAEp!%-s%27Q?H!wm$SAF!xN0EQ?!#`]%?J!sG&G!#iM:fQ!#iM$?OO1O1SAHO2SAI!t2'!t#2I!t#%!st0=eQ?KQ1fQAH!#iM~!#iMDU!#__J=g!#d>8Q2GQ=hQ;!'FU&WQ!-<k&!%O,J!#Y;1_!#T`%8!%5t/!#TJ%4f9!%OK2f!w/'8=!#h21!$SQ$AJQ!#g|$?A!w]%=pQ;V!t|&[!t|cc!t|'d!#VK/AK!u#+=!u#4!#gh'r!#gh1!$Q[$AL!u#$ZQ?D!u#&xQ;\!u#&_!u#E;cO4fA!tD<9m!#jr1!#fj$AM!sF&?H!#g21@O!,|L$S1!#g-5!#5l%3A!#67%N!#g-:S!#65%OQ1_QAO!,\Y0SAPfzfb!uRFrO4fD!uR1!#a=$f?f]fa!#f@2DO2SAQ!$M=&sO2SA!#f5/AQO1SA!#f50;t!v/%TO3SAU!#cSBAQQA!#f&&ASO2QA!#f&&!%D'$!$M@RsQ;t!$M@&t!#f&%@O4QAU!#f#5iO2SAV!uU&?^O2SAW!uU0VO1SAX!uU0?`O2SAYO2SAZO3SA[!uXDVQAX!uX'XO2QAW!#h\&`!#h\V^Q?`!#f|&`!#f,+hO4QA[!#f&>l!#e0%A\!$Mt-A\O1SA]O!$OrKm!#mJ8mO4SA^!}|1_!#fL'A`!tB0`O1SAa!tB,DfHO2SAb!sK0bO!,WN2mO2SAc!sK0!,q`$!#dZ$?nO!$NM0!s7$!x<%?oQ?n!#dW,?n!#dW-?oQ!$P#Q41!#cs,AdO2SAeQ!#f4'?t!tX3t!t:,uQ?t!tX/t!tX0uQ!$P#^3!#f-83O4SAf!wc1g!#f-/AhO2SAiQ!#f-%!,7R&!w-$5@O!$P#1w!#Mn/!s+%!#b@%!$3^$Q!#b='K!#b=4M!#R,/!sd'!#f&BCO!$P#0DO!#f#&!#e-/!sr$!#e|0F!$O|HFO2SAj!sq-!$O|>@3Q@4Q4DQ!$OC%!ss&>LO!#es9>O2SAk!#es5!vV&!$OI%Al!uX,Y!vY5!,\Y$SAm!sj1SAn!#es%l!x#-!s6$!x%%@:!tA1_!#e#+!#ej/n!#T,+<JO2Q>Q!$Oe3!$NK&!$Oe-KO2SAoQ2IQ<K!y10!#eW%!$NN&!#Su,>!-T/%>SQ!$L64!#dr%!#eN2!#dL$Q!$L32!s>'!#eE1!,`@$SAp!s3$!sY,!#eB&!sF'qeQA!%9k&!$N<&!#^1,b!#Zm+<QO2Q>U!$OK3!$N4&!$E5-R!z]%<R!{S0!#]v%!$N4&!#ZT,>!|D&>W!v-6!#dD%!#dx2!#cv$!v-4!s>'!#do1!#PE&r!s3$!v-4!sF+seQAsQ4_!$N&+!#df'\!#df+<]O2Q>!$O32!$Mz&!$O3-_!v$&_!{c0Q4f!$M|+!#dR,>!#Ql%>\!u~3!#ct&!#dL/!#cE%!uz1!s<+!#dC7PO2SAt!#c|$AuQAt!v%1Q!sB+veQAv!y/&n!y/5o!y/-lO2Q>c!y/4o!y/6o!v,&o!y/6!#cH%!#c|0w!v/%<w!y/6!#ba%!xY,@p!x}44!,XE2>q!#8b$!xp3!#b-&AweQAw!#cj%2!uo443!uo-}O2Q>q!uo3!sp&!uo0!#bu$IQ=!,Rq6!#br%!{x1!uo&>!uo85!{x7!#bF%!uy56!{x747!uf&x!s3$!v-5!sF'yeQA!$M_$;!#610Q==!#6/+=>O2Q>{!$MW1=!#6,4!#bH$IQ=@!#6&2!$LH+!#6$-~!u~&~!{x5!,ax4!#aj&!{x2!s<'!#bh7aO2SA!,eJ$SA{QAz!{x3!sB'|eQA|Q!#bb[!%9'V!%@',20O2SA}!%;_&A~!#b7FA}Q7ZO3SB0!#b%/SB1!,A=D!#dA}B1QA~!#c%p!uX%!#c%P}!#c%c!#RT$=V!#RT,!%;e$!#c@2;L!#c5,2!+_T%!sC,!#c5-!sD&!#c5LRp+04@fop+02Jp+03C!#c54;Lp+04!#C1%!#c5$!'%D$!t[7!#c2$!$}k%B2!s['QB!+aM$!tp1!#c/~!#c/~!#c/~!#c/~!#c/$=eQAP!&'9%3eO;i3h2S4pB013h!#aF$!#a@~!#a@3V!#YtD?>O4f8!#\H2Q2GQ??Q=i!&&0'!-uF,p+01J!$D|1H!ze'S!#`?1!-CQ'=pQ;!{?$GQ?BQ=q!&$i'!t$2N!$H&9;Y!#_@1<!t$+xQ;\!t$&FQ=y!t$&`!t$3R!t$:?H!#^|1@!t$%!#fi$N!#^y1A!sC$!$G&:BQ:Y!#^m:T!}p&3!}k$3!#mw$B4!#^p+B5f{fc!u,3U!$En/B6fsf^fb!#\$+;u!$Bt&=O2SB!%+a+;v!$Bl0!$NK$3SB8!%}mCuQ;v!#]H&vO2QB!%+Y&!%%v$!$BlR=Q>>!$Bl&>!#^?%AO4QB8!u=-w!u=&A\O2SB9!u=,x!u=0A]O2SB:O2SB;O3SB<!uCDwQ;x!uC'xO2QB9!uC&!#\P$!uCRA\QA]!#^y&]!#^&+iO4QB<Q4>Q;y!#[T';zO!#]ZKnQ;6!#]2'B!%-9/B=O1SB!%-9/IO2SB!%-9/B!-5Z4nO2SB!-5Z/B@!#]2,AdO!#[X0!s7$!w<%AeQAd!#[X,Ad!#[X-Ae!#]2S2!#Zw,BAO2SBBQ!#]2'Ah!tX3h!t:,iQAh!tX/h!tX0i!#]2_4!#]284O4SB!1kh/SBD!#]2/BEO2SBFQ!#]2%!,lc$!w-&5AO!$D7-v!#YR7!$Cf$Q!#YO'LO!#YO3N!#K[/!sd'!#]&BDO!#]&0!tw$!vv+j!su3!#],0G!#],HGO2SBH!sq-!#],>AlQAnQ4DQ!$CN%!ss&@!zG$!#],6!sJ$!#]&:!$CN$SBI!uX,Z!vY5\!sL&JO2SBK!sm/SBL!#],%m!wz-!s6$!w|%Ao!tD1_!#\O-!#],,o!#M|+>RO2Q<K!#],3o!#M~4>SO2SBMQ2IQ>S!#N%2!#\T-!#N',@B!tu%@B!#],6!#\W2!#],$2!#N/5!s>-!#],13!s<$!s0$!#Q$3!sC&SBNeQBN!#Vy%b!#T033c!#T0+>VO2Q<R!#Vy3c!#T04!#\Q$IQ>W!#T05!#\Q'!#T0,@!%{C%@!%{C7e!#T06!#\4%!#]&4f!#T063!-8h$!s0$!v'4!sC&SBOeQBOQ4_!#\M+!#]#'^!#]#+>ZO2Q<_!#]#1^!#]#4!#\P$IQ>\!#]#3!#\P'!#]#,@!$BS%@_!#T,3!#\U34b!#\+&!#T,2t!#]#=QO2SBP!sG%BP!#T&1!s?&SBQeQBQQ<sQ<uQ<vQ<xQ<yQ<{Q<|Q<~Q=0Q=2Q!%rC&p!#Yy,!#ZW,4!yM-tO2Q=1!#ZW34!yM6!%us%>w!yM6!#Y~'!yM/!$n^%@z!#ZW66!yM7!#Ya%!#ZW47!yM748!yM'48!#ZT4!sC%SBReQBRQ4_!#Yz+!#ZT'?!#3V,|O2Q=@!#ZT1?!#3T5~!u}&~!#3Q2!#Y}+!#3O,A;!u{%A;!yM4!#Z&34b!#YY&!yM3z!#3I3!yM,bO2SB!#5-$QBS!yM3!s?%SBTeQBTQ!#ZQ~!#ZQ?4O2SBU!#Yk'V!#ZQFBUQ?1O3SBW!#ZQ1X!#ZQ~!#ZQDXQBV!#ZQqW!#ZQS!vk+!#ZQf!#PM'!#ZQ9H!#ZQ-!$uH2H!#ZQ/!sD%!#ZQLSp+04Afxp!-h9%3D!#ZQ5Hp+04!$9-%!#ZQ$!$oW$!t[7!#ZQ$!$oV%B!#Ps%1_QBY!#ZQ%!tp/!$>Z~!$>Z~!$>Z~!$>Z~!$>Z42!#JV$u!#IX$Zp!+xy%27Q:Y!#3=%[!xP/BZQB!zK&B4!sG&\O!$>_8!t&%=bQB6O1O1SB]O2SB^!t2'!t#2^!t#%!st0=eQB5Q24QB]!$>_2!#[w20!#[wG!sL4i3i2S!%n4$i!sR=!$=l+!#WO0I!$>D4AJQ?@!&vx'Yp!-j-$SB_fI!|3'U!#[w1!&^[%!#[l%!s1%ALQ?C!sm+]p+03@O3!%dD-!#[a0=!sj+FQ=y!sj&MQ?!&xS+!&mF$!sj-AN!#[K1!#[-$!sC%:!$}:2BO!$;F$TT!su%|fdp+03G!#[X5CQ:[O4SB`!#[[8U!~z&a!~u$a!$;J%SBbQ31O3SBcO3SBdfsf_fcg00f?SBe!sm$w!#>D%6]!sv%f0O3SBfp!&O<%Bg!ya'!%q--Q6h!sT/hO2O2O2i3j2iv!xe$jSBiQB`QBc!#Z8+>?!$9D&bO2SBj!#Z8'>@!$9<0dO!#\O%k!%b&C?Q>@!#[X&@O2QBj!$96&dO!$96UbQ?d!$96&d!#\O%BO4SBlQBk!u@-A!$>5&yO2SBm!u@,BQ;|O3SBn!u0DAQ>B!u0'!}o$m!$=r&z!u0V;yQ;z!#]3&z!#\<+jO4SBoQBnQ4>Q;}O1SBpQ!#Cz$;~O2SBqQ4>Q<3O1SBr!s?&<4O2SBs!#[j+!yo$tO1SBu!sI&41QBt!#54$v!#[p/oO2SBwO1SBx!sQ-w!sQ%y!#ZD%!#ZU$z!#ZG/BA!#Z%'BBQBA!#ZG,BA!#ZG-BB!#ZG'SB{!#[|J3!#Yi+O2SB|Q!#[y'!#Yw$}!t[1!t=-FQBE!t[/E!t[0F!t[-~!#\#V5!#\#85O4SC0!#\#/C1!#\#-O2SC2Q!#[|%!$9i$SC!/1<&5wO!$:30!#G~'2O!-kr6SC!$tn%!$9u%SC!$tn+3MO!#Xd3!&P<0!sj'6!#\BDEO2SC7!#\E/FO2SC8!w?'H!s{39!#\H2H!$yM3C:!#\K8H!tq0!sP$;!#\K;BIQBLQ4DQ!$9~%SC<!sv&AkO!#\N9@O2SC=!#\Q5SC>!vn&!$:2%C?!ug,[!vn5!-o]$SC!sw$A!sp1B!#\T%!$wN%CC!sp+1n!xT%BM!sX1!$uo%!$wI&CE!#\]-20!#P,+@?O2Q>S!$g`,CF!#S1$!$wN&CG!#P5/!#\/$IQ@B!y[0SCH!#\c%!$wI%CI!#P=0p!#9-$Ap!#P=/SCJ!#\i%!$9d%CK!#\l23!#PG2SCL!#\o%!#\<%CM!#\r2!/:3$!s0$!s\,N!#\u+!sF%SCOeSCPQCO!#\x%!$w9%CQ!#\{/d!#VT+@MO2Q>W!vL/R!#\~%!$w>%CS!#VZ/!#\P$IQ@!%cR0SCT!#]+%!$w9%CU!#V`/Ar!vL&r!vL2V!#]2%!$:&%CW!#]52g!#Vf2SCX!#]8%!#\]%CY!#];2!-p7$SCZ!s3$!s_,[!#]A+!sI'\eSC]QC\Q4_!$w6'C^!#]G+>[!#]G+@[O2Q>\!vK/_Q4c!$w;'C`!#]M/!#\v$IQ@!$;N0SCaQ4f!$w,'Cb!#]S/A!/T@$QAu!vG2cQ4i!$:H'Cd!#]Y/!#\z&!vC/eQ4j!#\z'Cf!#]_8RO2SCg!sc%C!#`_'SC!%`;%Q!sB&SCieSCjQCiQ>kQ>mQ>nQ>oQ>pQ>rQ>sQ>uQ>vQ>xQ!%\o&p!$s{+C!%`]05!z:-wO2Q>!%`P-Cl!#]k%!$t$%Cm!z:1!%`P%@!%`P1Cn!#]q%!$s{%Co!z:1x!vq&x!vq2p!#]w%!$8D%Cq!#]z28!z:5r!#]}%!#]J%Cs!#^$29!s?$!s0$!s\,t!#^'+!sF%SCueSCvQCuQ4_!$sr'Cw!#^1+>}!#5&+A7O2Q>~!vH/x!z7$!$sw%Cy!#5$/!#]`$IQA;!#5$1zQ4f!$si'C{!#4~0!%`9%A!%`90SC|!z7$!$8_%C}!#^C/!#]d&!v@/~!z7$!#]d%D0!#^I8cO2SD!#kc%D!%/@+D!&Wq%Q!sB&SD3eSD4QD3Q!#^O~!#^O>;IO2SD5!#[7G!#^L$D5!$tz$D6Q!&S#1D!-T6`!te%!-SY+D8!#^WBD8QD!#\_%!#\]V!#M2+!#\]%27!'>{$2VO2f!#Zn&7!'BZ%VO2SD9!#\o$!sh$D9!sh/!%R_%!xX%!s++!#\S04Fp+04Bftp+03@O!-Jp$I!t4+p+04!$dg%D:p+0!/1@$!t:%:!#RE04!,'f$!#[~~!#[~~!#[~~!#[~~!#[~,!#T++QB`O3SD;p!,XM%!wx&;!#T&6!sR$!x%&Q!#T|$BiQBbQ31Q!#Qg$!#O`$BpQBqQBrQBsQBuQBvQBxQByQBzQB{Q!#Lz$B}QB~Q!#Jp$C3QC4QC5Q!#IH=C7QC9QC:Q!#GyCC<QC>QC?QCBQCCQCDQCEQCFQCGQCHQCIQCJQCKQCLQCMQCNQ!#Br$CQQCRQCSQCTQCUQCVQCWQCXQCYQC[Q!#?m$C^QC_QC`QCaQCbQCcQCdQCeQCfQChQ!#<rLCkQClQCmQCnQCoQCpQCqQCrQCsQCtQ!#9p$CwQCxQCyQCzQC{QC|QC}QC~QD0QD2QD4QD3p-!%p?'!s%D!-q$$2lP!-p_$g02m<SD<!s1&eQ1KQ2z!&C@&D=!-pl&{O2SD>O3!-q=0zO2Q!sb$Q!sP,xO2O3O3O3Q5D!t2+nF!s-&o!sJ$eO2Q5I!st3|O2!s7&D>!s@1yO2SD?!s:1u!sT+!s7&tO2SD@!s:'GQ5H!tV%!s$'Q5LO2O2!uy%!tk+Q!s~+D@Q5K!sO+!#:c&!s7$!&g?1!-s;;=!&g[%:O2O4f4Q5PO4f2!sQ'Tf6!-q{5<O2f=!&h/+!sj+;O!,]S%!-sW+S!-ry+!tE3!sw-=!sw1!sy%W!'f?&!#<v@!s=;!-qaH!-j`%!%2Y%!-qB1FQ5hO1O2O3SDA!-m&&!ym$BO3!#<l&!-qJC!tocd!to=~O2!-s3+9Q2M!{i%C!tlN!tJA!-s,$!-kg3!#AIm!&mX'=KO3SDDQ3tQ!&jZI!&jO%!#xd'DE!-nNa!tL%!ueL!srAC!-qPO!#z&,!t<W!-td/}!-se'!tDDQ!t9X3!-y1&2M!t9+g02oX!s]7f?O6!vjb!uT0|!uTL!szL5g!sziDB!-w4mb!#Hb/!sra!|r%!#3,$;O2SDFQ!-wp'b!t0hlQ3tQDF!sr3!ywW!%Be-5d!&r<$DG!&qg$DH!v41!#3xV!sj%!#N8I!#N&$DG!#6N&!$&D'!s$;!#L}F!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wi3k5__x1!&gB$ki3l!s5$!#x|$li3m!s5$!'`Q$mi3n!s5$!&hD$ni3o4__p!sR%o!#BOM!-yn'!#YJ&1ef=O2SDIf6!$54,!-z=0DIf!%M+,Q!-z6$4!#Hc'1_f3!&u/33!#Ob,4!sD$f6!#mD&f!%]i$!#ia$f6O2SDJ!s3&@O2SD!0H$,@O2fEO2QDKQD!#sH$Kf@!sd&7f@f!&-p'f@!-{>$A!s7$f@!s/%!#Oj%Q1_f!/VT%DL!$U=$DMf@!#Ju+!%}N-QDL!#Q+7!s+q!-|@UpB113k!s+$l!s+$m!s+$n!s+$of0Q2I!#_&%KO2!'-?/eO2SDN!#Fg$!#gv$T!#Yz%D!s3,p+04B!sg$p+04Ap+04CQ2DQ!s_'DNp+04G!-|C+!#T&&2Tf6fTp+01]p!/r{&Mp!&y%%2Pp+03!%'k$p+0!+73%p+0!'nc$ap!+p/&cOM!|\$I!w|/p!/p%$!x#$!%:,$SDP!#Ts1P!x&0O!#Tq~!#Tq~!#Tq~!#Tq~!#Tq>bO3SDQ!#Tq1Q!#Tq8b!#Tq'g01IRSDR!#Tv$O2O6O6Q2Q!#U,&dO3e!s5&!$':$!$&x-!-9e+Q!$&k&pB013j!s^%O9p!$1ZMi3p2S!sf%p!$2-b!$/O'Xp!,Kg$g00nJSDSQ!+=U~!+=U~!+=UO!s+&2Q:p!+9=$DT!+92%tO2SDU!+=p-xO2SDV!sY,9!,1|%DW!+:J-nO2SDX!t,4!,3S%DYQ69Q:tO4SDZ!s]-40O2SD[!tj9!tM%rO2SD\!t_-!#ro$2SD]!sQ,8S!t6&^O4SD_!sa&zO2!sz39A!sO&`!sJ&vO2SDa!u$-!,`a%DbO4SDcO!+>UD!sn%sO2SDd!tu2iO2SDe!tu-!-6b$SDf!sL/mO2SDg!tx41!sR&h!t0&wO2SD!-9{,:!,c5%D!,dd1oO2SDk!tz99x!sZ&l!-y-/8!,9k%Dm!xd+yO2SD!+@\38}!sO&!+@\&uO2SD!+@\,:a!sG&qO4SD!,b,%p+01b!+<]$40!+?V$aQ3Cfm!,b'N!z,$!yx+DYQ6O!yg$O4Q!yW3PQD]QD^!+f\-D`!+?PGDeQ!wb$!wU+Dh!+?P,!vt2DlQ6XQ!vR%!+?M&Do!+?M840!+?M~!+?M@24O!$12&O3SDsQ!+:j4C0O1SDt!+:j-24!+:j6Ds!+:j,C1O5SDu!u$1^!$2e1!+>}845O4SDv!+>}3DuO4SDw!+>}0C0QD!%2v%DwQ1_QC0!#|}%!#E'$!+>}<47O4SDx!+>}~!+>}726O!tM'O3SDy!w96DxO1SDz!w906!w98y!+>}3Dx!%[-3!$2q0!+>t=23!+<u'43!+>t,42O!+>t823O!+>t%44O!+>t=Du!+>t9QQ5A!+>g;P!+>g?43!th&Q5A!+>g%L!#Fh$1!+>g<NQDtO2SD{O!+>g]Q!+>g448!$t'%D|!+>a/Q!+>aH<<!+>T/QO!+>TK!$H9$!sz&!+>T0S!+>T~!+>T948O4SD}O!+>T-45!+>T$D|O!+>TLD|O!+>TU:O!-o[047!+>QB<=!+>DbO!#{u$!xk$~Q!+>A'O!#40&!+>A4P!sX+!tU&1Q<<O2SE!x@$!0oe%!+>>&E0!+>>DOp!+eL&Jp!+>C&!%j]$p+03H!y@%G!+>,%N!+>,$?!+>>'!s7&>!+>>$F!+>>-=!sF$!tK$+03E!+>>5O!+>>%M!+>>-Cp!}C$!+>>K<=!+>>GB!+>>5B!+>>$FO!-4|~!-4|~!-4|mffQ!#Kk~!#Kk?!#Kb~!#Kb59~!#Dz$E1Q!#H$&Di!#B~59Q:cO4SE2!#C%5jQ:eQDmO4SE3QDnQ!#Ei$!#D-2!#JP&p!/pS%E4QDc!#EE/ZQ!#Lq'DWQDUQDTO4SE5!#F_+a!+\>%o!#F_$`Q3Cfl!#F_O!uO4O!uO$!uL56P!uL'Q!#Hq'Do!#F_H!#G?%E!,3Q&D`!#F_-!#O#0DYQ6XQ:t!#F_/W!+_-9o!#F_~!#F_A3!#BL$4O4O3SE6!#BL5BCO1SE7!#BL/3!#BL6E6!#BL,BDO5SE8!#F_>4!#F_:4O4SE9!#F_3E8O4SE:!#F_0BCQE!/`g$QE:Q1_QBC!#F_J6O4SE;!#F_~!#F_85O!tM'O3SE<!w96E;O1SE=!w905!w98<!#F_3E;!#F_]2!#Dm+2!#F_-1!#F_:2!#F_'3!#F_>E8!#F_9PQ5@!#F_;O!#F_@2!th&Q5@!#F_%K!#F_$0!#F_<MQE7O2SE>!#F_^PQDzO2SE?!#FJ/P!+^,QAO2SE@!#FW/P!#FWL!%D7$!#FW7R!#FW~!#FW:7O4SEA!#FW04!#FW$E?!#FWME?!#FWV9!#FW26!#FWC<!#FWbN!#FW+EB!#FW+NO!#FW2!#Fu$1_f1QE@O2SECp!#G#+!#FF'C!#FFDNp!#F<5p+03!%;f%!y/$F!#F5%M!#F5'!s71=!#FF$E!#FF-<!sF$O!#FF%D!#FF5N!#FF%L!#FF-Bp!}&$!#FFL<!#FFGA!#FF5A!#FF$E!#FF~!#FF~!#FFffe!#F>~!#F>7!#jq~!#jq6?!#F5%DQ!#i-&Da!#BT59Q:oO4SEE!#BW5bQ:s!#jM$EFQDVQ!#E?$!#C\2E3!#F5+kO2SEGQDr!#Ds-E2Q!#gX'DfQDdQE1O4SEH!#F5+`!#CE%n!#F5$_Q3Cfk!#F5O!uO4O!uO$!uL56P!uL'!#Gs/!+~@G!#Fm%EG!s^'!+~@-!#j[1DhQ6XQ:c!#JN$!ut+!#F58n!#F5~!#F5A!#4Y$43!#Az$I!#Az5AfO1SE!,v9/22!#Az7I!#Az,AgO5SEK!#F5>3!#F5:3O4SEL!#F54KO4SEM!#F50AfQEM!#F5%MQ1_QAf!#F5;C0!#Ez6DwO!#C^L1!#Al+1!#C^-0!#C^:1!#C^'2!#C^?K!#C^9OQ5>!#C^;N!#C^@!#CJ$O3Q5>!#C^%J!#8L$o!#C^<LQEJO2SEN!#C^^OQE=O2SEO!#C^/O!#C^Q@O2SEP!#C^/O!#C^L!&dG$!#C^7Q!#C^~!#C^:6O4SEQ!#C^03!#C^%O!#C^NO!#C^G!#dJ,5p!#dJ$!#CN@E@!#CNbM!#CN,R!#CN+MO!#CN2!#Cl$!#CN$PO2SESp!#Cv+!#CN'S!#CNDMp!#CD5p!,r3&F!xw%E!#C=%L!#C='!s71!0wc%D!#CN-;!sF$O!#CN%C!#CN5M!#CN%K!#CN-Ap!|r$!#CNKE@!#CNG@!#CN5@!~$%D!#CN~!#CN~!#CN^fd!#CF~!#CF-!#bL~!#bL6!,BG%ET!$&8&QDp!#?\59Q:iO4SEU!#?_5qQ:b!#bk%VQDiQ!#BG$!#C=3!-hA,jO2SEWQE5!#A{-EEQ!$,i'D^QD\QEDO4SEX!#C=+_!#@M%!-Ky$1^Q3Cfj!#C=K!uO8O!uO$!uL56P!uL'!#B,0!#C=F!#Cu%EW!s^'W!#C=,E!-@K0D`Q6XQ:o!#GV$!ut+!#C=8m!#C=~!#C=A1!#C=$!/u0$EY!#C=5?rO1SEZ!#C=/1!#C=7Y!#C=,?sO5SE[!#C=>2!#C=:!zx$\!#C=4[O4SE]!#C=0?rQE!1bo$QE]Q1_Q?r!#C=;BC!#C=6E:O!#C=L0!#AK+0!#C=,3o!#C=:0!#C='1!#C=?[!#C=9NQ5;!#C=;M!#C=@!th'Q5;!#C=%I!#8;$n!#C=<KQEZO2SE^!#C=XD{!#C0/N!#C0Q?O2SE_!#C0/N!#C0L>O!#C0;P!#C0~!#C0'Dv!#Bu02!$#-%{!$#-N{!#BuG!#`h,5p!#`h$!#BuAP!#BubL!#Bu,`!#Bu+LO!#Bu3R!#Bu+_O2SE!#|_$O!#Bu0a!#BuD!'J%$p!#Bk0p!#}}&E!xd%D!#Bd%K!#Bd'!s71;!#Bu$C!#Bu-:!sF$O!#Bu%B!#Bu5L!#Bu%J!#Bu-@p!|R$!#BuLP!#BuG?!#Bu5!,q,%C!#Bu~!#Bu~!#BuVQ68!#Bn~!#Be~!#Be/:l!$G`&QDU!#>s59Q:=O4SEb!#>v5TQ:n!#_2%cQDaQ!#A^$!#BT3VQDeQEH!#A,-EUQ!$ES'DmQ:hQETO4SEd!#BG+^!#?W%!0'o$1]Q3Cfi!#BGL!uB,!u176P!u1'!#A%0!#B9F!#Bq&!$J=&Df!#B9-G!sV0DoQ6XQ:i!#FR$!uf+!#B98l!#B9~!#B9A0!#B9$1!#B9$e!#B95>EO1SEf!#B9/0!#B97e!#B9,>FO5SEg!#B9>1!#B9';@!#A~4gO4SEh!#A~0>EQE!10{%EhQ1_Q>E!#A~;Af!#A~7!%jX0!,ZL@o!#@4'3o!#A~-n!#A~91o!#A~'0!#A~?g!#A~9MQ5!,Z?<L!#A~?3o!th&Q5!,Z?&H!#7D$m!#A~<JQEfO2SEi!#A~XE>!#A~/M!#A~Q>O2SEj!#A~/M!#A~L!%d@$!#A~7O!#A~~!#A~'E9!#A~01!#]u%>!#]uN>!#A~HQ!#A~03!#A~C_!#A~bK!#A~,!-Q-,!21j'!#A~+`!#A~+jO2SElp!#BN+!#A~'l!#A~DKp!#At5p!#y]&D!xd%C!#Am%J!#Am'!s71:!#A~$B!#A~-!s'$JO!#A~%A!#A~5K!#A~%I!#A~-!%ZX%!#A~L_!#A~G>!#A~5>!}`%B!#A~~!#A~~!#A~Nfc!#Aux!#Al~!#Al,f!$^o&QDd!#>N59Q9yO4SEm!#>Q4E1Q9{!#]a%nQDpQ!#A'$!#Al3cQD]QEX!#Bn-EbQD!0Uc&:tQ:vQ:lO4SEo!#Al+]!#?2%k!#Al$\Q3Cfh!#AlL!uB,!u176P!u1'!#@\0!#AlF!#BL&!$fz&!#_E$!#Al&W!sV0DWQ6XQ:=!#Ej$!uf+!#Al8k!,xU~!,xUAo!#Al$0!#Al$p!#Al5<7O1SEq!#Al-1o!#Al7p!#Al,<8O5SEr!#Al>0!#]#:0O4SEs!#B#4rO4SEt!#B#0<7QE!23M$QEtQ1_Q<7!#B#;?r!#B#7]O!#B#L!22g+3n!#B#-m!#B#:n!#B#&3o!#B#?r!#B#9LQ58!#B#;K!#B#@n!th&Q58!#B#%G!#7E$l!#B#<IQEqO2SEu!#B#YN!#B#/L!#B#Q=O2SEv!#B#/L!#B#L!&[|$!#B#7N!#B#~!#B#+L!#B#00!#B#%N!#B#NN!#xvHv!#B#02!#B#Cj!#B#bJ!#B#,w!#B#+JO!#B#3k!#B#+vO2SExp!#BO+!#B#'x!#B#D!&+_$p!#Au0p!#x6&C!xd%B!#An%I!#An'!s719!#B#$A!#B#-8!sF$O!#B#%@!#B#5J!#B#%H!#B#-!uf$G!#B#Mj!#B#G=!#B#5=!}`%A!#B#~!#B#~!#B#Ffb!#Awo!#An~!#An,q!%$G&QD\!#>P469!-<L$Ey!#>S4EDQ:<!#\{%zQDUQ!#A,$!#An3nQ:eQEd!#Bp-EmQDd!tP'cQ:aQ:fO4SE{!#An+\!#?4%j!#An$[Q3Cfg!-;\,E|!#AqB!uE,!u476P!u4,}!#CL2!-bZD!#D_&~!-<N+!#^u$!$<7&!-<d0DfQ6X!#EY$F0!ur0!#Az%SF1!#A}1j!#A}~!#A}An!#3P$oO4O3SF2!#A}2;<!#Au/n!#Au6F2!#Au-2O5SF3!#Au=!#Zg$!#\c$?!#Ab3F3O4SF4!#Ab0;;QF!&<~%F4Q!,e'$!#Ab:>E!#Ab7hO!#AbLm!#?p+m!#Ab-l!#Ab:m!#Ab'n!#Ab>F3!#Ab9!1WM,iO2SF5!#Ao;J!#Ao@m!tu&QF5!#Ao%F!#75$k!#Ao6!-3T%!#AbT^!#Ab/K!#AbQ<O2SF6!#Ab/K!#AbL!/TX$!#Ab7M!#Ab~!#Ab+\!#Ab/3o!#Ab%^!#AbN^!#\cH9!#Ab01!#AbCv!#AbbI!%s,$F7f1O2SF8!#Ae+IO!#Ae3w!#Ae'F6O2SF!#[,+!#Ae+F9!#AeDIp!#A[5p!#v~&B!xg%A!#AT%H!#AT'!s718!#Ae$@!#Ae-7p!&7a'+03?!#Ae5I!#Ae%G!#Ae-=p!|H$!#AeLv!#AeG<!#Ae5<!}V%@!#Ae~!#Ae&SF:!sW&!#Ah~!#Ah/fa!#A`f!#AW~!#AW,j!$v<&Q:h!#Ya$!#>0-69!-SR$F;!#>34ETQ9x!#>3%<QDdQ!#@n$!#AW3zQ:sQE!#BY/EyQD\Q:!%=L,[!#>U%!03V$1ZQ3Cff!#\6K!u1-!tx76P!tx'!#Bv2!#\6D!#A{$!-UR+!#Ax%!#A=%]!sV0D^Q6X!-V@$D\!sV'oQ:p!#\66i!#A7K;7!#?@>n!#Z793nO4SF=O3O5Q;8!#?B13Q;!1U?$Q;8Q!-P5$!#?B:<7!#?B7tO!#?BLl!#=C+l!#?B-k!#?B:l!#?B'm!#?B>;7!#?B9J!#?B+hO2SF!$TK<I!#?B@l!tu&QF!$TK&E!#4j$j!#Z3<GQ;5O2SF?!#?OYi!#?O/J!#?OQ;O2SF!$pv0J!#?OL:O!#?O;L!#?O~!#?O'!-ND,!wf$n!#?O%i!#?ONi!#?OHL!#?O00!#?OBF6!#?ObH!#?O%A!#?O$!$pV,HO!#?O2!#?m$!#?O$@O2SFCp!#?w+!#?O'!$pVEHp!#?E5p!-OJ'!xg%@!#?>%G!#?>'!s717!#?O$?!#?O-!|0$GO!#?O%>!#?O5H!#?O%F!#?O-<p!|U$!#?OKF6!#?OG;!#?O5!/S3%?!#Z6~!#Z6~!#Z66f`!#?D]!#?;~!#?;,4!$oB&Q:v!#<-':u!#;x-:m!#>A+!#<l2F<Q:bQE{!#?s-F;Q:hQ!-pM$!#>q$Z!#<7%h!#>q$YQ3Cfe!#>qI!s+%L!tuE!s+&P!-m1'!#=o2!#YACx!-n|4:a!-mi'!#Y>1mQ6XQ:0!#Bl$!sV&!-sT$!#?#4h!#Y8~!#Y8Al!~R%m!#Y8$D!$nO6^O1SF!/<_0l!#Y@7D!$nO-_O5SFF!#@~>m!#@~':W!#Y@4FO4SFG!$n<1^QFG!#Y@%GQ1_QA^!#@|;;!%587F!%2tM1k!#>}+k!#@|-j!#@|:k!#@|'l!#Y@?F!#@|9I!#@|+gO2SFH!#@|;H!#@|@k!tu&QFH!#@|%D!#6?$i!#@|<FQFEO2SFI!#@|Yu!#@|/I!#@|H;A!#@o/I!#@oL!&u'$!#@o7K!#Y@~!#Y@+s!#@o0m!#@o%u!#@oNu!#@oH\!#@o/3o!#@oC!$mtZ!-hJ$!#@X$!-h@%!#@X-!$m`+;AO2SFJp!#A$+!#@X'!1@OD!$Q_$!#@N2p!-hr'!xP%?!#@G%F!#@G'!s716!#@X$>!#@X-!v=$!un$p+03=!#@X5G!#@X%E!#@X-;p!|1$!#@XL!$m`H:!#@X5:!}?%>!#@X~!#@X~!#@X-f_!#@PT!#@Gg!/,AA!#>S&!/36&!/3+&:bQ:d!#=C-:y!#=53!#>E9:m!/+z/:p!/+z3:zQ!//h1!/+iL!-mX|f^!wiL!#E%~!#E%,9!/5+&Q:p!/0s59!/\S$FKO!/0v4qQ9A!/0v$FLQ:vQ!/3d$!wq4gQ9{Q:k!#C2/dQ:!$Su&9yQ9wQ9|O4SFM!#E\+X!wi&f!#E\$WQ3Cfc!#E\R!uP5!u?1!u-%!tb&!y;%!z/;g!/\1+!zY&!z/&!/:|0:cQ6X!/\w$!uX2!z=6f!#E@~!#E@Aj!#7:$k!#E@$N!#E@2:S!#E8/j!#E87N!$U7-<O5SFO!#E8>k!#E8+V!#E84OO4SFP!/3=1RQF!'R+%FPQ!,hY$!$U7;^!#E87!#SN$!#E8Hi!#C9+i!#E8-h!#E8:i!#E8'j!#E8?O!#E89G!#E8+eO2SFQ!#E8;F!#E8@i!tu&QFQ!#E8%!%eI%g!#E86:T!#E'XF!%Py0G!#_%Q8O2SFR!#E8/G!#E8L!,}W$!#E87I!#E8~!#E8'F=!#E80k!#E8$F!%PfNF!%PfH!#FK,!uW$m!#E8B;>!#_%b!1S@$SFS!#_%$T!#EO+EO!#EO2!//k$!#_%$RO2SFUp!#Cn&!#EO,U!#EODEp!///5p!#^A&>!$Zx%!#E>%D!#E>$5!#EO'!s7&4!#EO$<!#EO-!s8$DO!#EO%;!#EO5E!#EO%C!#EO-!sb$B!//9M>!#EOG8!#EO58!}V%<!#EO~!#EOzf]!#@TB!#@K~!#@K,1!/Ot&Q9~!#Z}$!#=;-69!/wP$FV!#=>5jQ8}!/Q1$FWQ:aQ!#?b$!#^p3LQ:<Q:wO4SFX!#AP+FKQ:pQ::!#@=+W!#=i%e!#@=$VQ3Cfb!#@=Q!uB6!u11!tx%!s2%!#?;%!#@=3!tu/!ua&oQ6X!/tb%!$T\&:7Q:8!#?y6e!#?yK:N!#>&>jQ!#v<9jO4SFYO3O5Q:O!#>+1JQ:!0BL%:OQ!/nW$!#>+::|!#>+6;!{S&!#>+Gh!#<,+h!#>+-g!#>+:h!#>+'i!#>+>:N!#>+9F!#>++dO2SFZ!#>+;E!#>+@h!tu&QFZ!#>+%!%]/%f!#\><CQ:LO2SF[!#>9YI!#>9/F!#>9Q7O2SF\!#>9/F!#>9L!/3c$!#>97H!#>9~!#>9'!/lf,!wf$j!#>9%I!#>9NI!#>9G!/H;,!uW$l!#\KCR!#>9bD!$QI+F]!#>6+DO!#\_3T!#>6+\O2SF^p!#>^+!#>6'^!#>6DDp!#>+5p!/mf'!$W/%!#=}%C!#=}'!s713!#>6$;!#>6-2!sF$O!#>6%:!#>65D!#>6%B!#>6-8p!|R$!#\_LR!#>6G7!#>65!0u0%;!#>6~!#>6rf\!#>-9!/h9~!/h9,9!/dR&Q:?Q9BO4Q:<Q:>!#WR/5!#=$&SF_!#=^5WQ9xQFMO4SF`!#>c+FVQ9~Q:2!#=^+V!#;N%d!#=^$UQ3Cfa!#=^R!t{=!tj1!tY/!u=&iQ6X!03^$!/hy'!08F%!#=B4d!#V=~!#V=Ah!|p%i!#V=$a!%Gi6LO1SF!2A>0h!#VE7a!#VE,?MO5SFc!#?A>i!#?A'9g!#VE4cO4SFd!%GV1LQFd!#VE%dQ1_Q?L!#??<!0ZO7F!3Wk$!#??Hg!#=@+g!#??-f!#??:g!#??'h!#VE?c!#??9E!#??+cO2SFe!#??;D!#??@g!tu&QFe!#??%!%Xx%e!#??<BQFbO2SFf!#??X;:!#??/E!#??H:X!#?2/E!#?2L!/L~$!#?27G!$6H~!$6H+1!#?20i!#?2$!/c\%!/_4I:!#?2G!#WX,!uW$k!#?2C\!#?2Y!0,+$!#>v$!0+z%!#>v-]!#>v':XO2SF!y~$!#?F%!#>v'g!#>vDCp!#>l5p!0,T'!$TC%!#>e%B!#>e'!s712!#>v$:!#>v-!s?$BO!#>v%9!#>v5C!#>v%A!#>v-7p!|1$!#>vL\!#>vG6!#>v56!}?%:!#>v~!#>vjf[!#>n0!#skhA!#<kG!0OF&!0O<&9xQ9z!#SS$!0M60:;!0H;+:BQ:?Q!0Jm&!0GtB!00`\fZ!v7$!#Am~!#Am,>!0OU&Q:8!0K:59!0x_$FhO!0K=49Q8S!0K=$Fi!v9,SFj!#B729}Q91Q:2O4SFk!0MR,zQ9!1sO&8~Q8|Q9!sI$l!#BH+T!w'&!2><$1SQ3Cf_!#BH6!tC/!t2/!t8&yQ6X!0w{$9wQ!t/'!x1+b!#AZ~!#AZAf!#3T$g!#AZ$!2V]39a!#AR/f!#AR%SFn!#AU0!2V[-;bO5SFo!#AU>g!#AU+e!#AU4oO4SFp!#AU09`QF!'i?%FpQ!/ZQ$!%++;L!#AU7dO!#AULe!#?V+e!#AU-d!#AU:e!#AU'f!#AU?o!#AU9C!#AU+aO2SFq!#AU;B!#AU@e!tu&QFq!#AU%!%<X%c!#AU6!0mq%!#YaT[!#AH/C!#YaQ4O2SFr!#AU/C!#AUL!'2E$!#AU7E!#pt~!#pt+Y!#AU0g!#Ya%[!#YaN[!#YaH1!#AU0i!#AUB:U!#Ya\AN!#YW$s!#A_+!+/g%!#A_,!0H`$!#YW$rO2SFtp!#?~&!#A_,t!#A_DAp!0Gy5p!#Xo&:!$<b%!#AN%@!#AN$1!#A_'!s7&0!#A_$8!#A_,!0qN$@O!#A_%7!#A_5A!#A_%?!#A_-!v~$>!0H'MU!#A_G4!#A_54!}I%8!#A_~!#A_Zp+01NQDS!#>8~1AQ96!0h?&Q94!#VL%!14I&:0Q69!19?$Fu!0cu-!sE&1Q8C!0iT$Fv!#<@+SFw!#YI3iQ9AQ:@O4SFx!#?@+FhQ:8Q9?!#>#+S!#<y%a!#>#$RQ3Cf^!#>#7!t2-!sy/!th&7Q6X!15l$!t/=!#>&I9X!#<0>fQ!#nz9fO4SFyO3O5Q9Y!#<21RQ9!'Ac%9YQ!1/J$!#Va;D!#<26:!%5`$!#<2Hd!#:3+d!#<2-c!#<2:d!#<2'e!#<2>9X!#<29B!#<2+`O2SFz!#<2;A!#<2@d!tu&QFz!#<2%!%6c%b!#Va<?Q9TO2SF!&wvYF!1Y}0B!#<?Q3O2SF|!#<?/B!#<?L!xp%!#<?7D!#<?~!#<?'!1,N,!wf$f!#<?%f!#<?Nf!#<?G!0_C,!uW$h!#VnCr!#<?\?H!#<?$}!#<?+!+yM%!#Vx-!1Xo+F|O2SF~p!#<g+!#<?'~!#<?D!{`$!#<52p!1-;'!xZ%8!#<-%?!#<-'!s702o!#<?$7!#<?-n!sF$O!#<?%6!#<?5@!#<?%>!#<?-4p!|H$!#VxLr!#<?G3!#<?5!28i%7!#<?~!#<?Rp+01MQDS!#<-x8L!0zg&Q9DQ8T!1HA$9C!#SH-9:!#9}+SG0!#;d3vQ8}QFlO4SG1!#<l+FuQ94Q!1N=$!#:[$R!#:[%`!#;d$QQ3Cf]!#;d6!t2/!sy/!#;d%0Q6X!1K2$!t/F!#;g5!sB$!#Rn~01d!{J%eO4O3SG2!#mJ5=tO1SG3!#Rv/d!#Rv&G!#mM0G!%=@,SG5Q=vO5SG6!#=o>e!#=o'8l!#Ry3G6O4SG7!#=m0=tQG7!#=m$G7Q1_Q=t!#=m;9`!#Ry7pO!#=mLc!#;n+c!#=m-b!#=m:c!#=m'd!#=m>G6!#=m9A!#=m+_O2SG!%X4<@!#=m@c!tu&SG9QG!%X7&!%2n%a!#=p<>QG3O2SG:!#=pX:Q!#=p/A!#=pH9h!#=c/A!#=cL1O!#=c;C!$,_~!$,_+H!#=c0e!#=c$!0y=%!0tmIQ!#mSHY!#=c0g!#=cC|!#=cY!1D?$!#=Y$?O!#=Y3}!#=Y'9hO2SG;p!#>%+!#=Y&G;!#=YD?p!#=O5p!1Dd'!$JD%!#=H%>!#=H'!s71n!#=Y$6!#=Y-m!sF$O!#=Y%5!#=Y5?!#=Y%=!#=Y-!so$<!#=YM|!#=YG2!#=Y52!}?%6!#=Y~!#=YJfY!#m3/!#=ED!1_{-!1c8-9@!1^G+9GQ9DQ!1`yM!#;=-P!t<%!1ZW$!1Z4$!1VqA9[f\!xS%!1V9:\!1V9'!3;J$!,A5%!#6y$\p+!1V@-!x]%\Q3TQ6t!s9%!#6y&!sP$!1VM8!1V;7\!#6g$!1Us$!1R[C!1Qg:!1Of-!1O:$!1N<-!}@$!1L{/!|m$>Q!1L_<af2Q9sO4Q!1Ke~!1Ke@p+01KQDS!#DNgQ!1j8&Q9=!1f#59!2<x$G<O!1f&4>Q7w!1f&$G=!zr,SG>!#ph33Q8EQ97O4SG?!1h?+90Q8|!tV'DQ8BQ8FO4SG!1@Y,P!{a&^!{a%OQ3Cf[!#E%7!tC-!t2/!t+&~Q6X!2<1%|Q!t/N!|j/O!#E%~01b!#6r$c!#D3$A!#E%28e!#Dy/b!#Dy'B!#Dy0A!%$y-KO5SGC!#Dv>c!#Dv+i!#Dv4CO4SGD!#Dv08dQGD!#Dv%DQ!--9$!#Dv:=t!#Dv6G7O!#DvLa!#Bw+a!#Dv-`O3O3f[!#Dv4a!#Dv'b!#Dv<[QGC!#5&-[!#5&-[p+03?Q4}!~w/[!3I>-p+01MO!+tp3!#5A&!sg$>!#E<@a!u;&SGEQ4}!#5S%!$w%%_f[!#E<48!$3\YF!&TA0?!#[yQ0O2SGF!#E</?!#E<K!3?;%!#E<7A!#q:~!#q:+y!#E<0c!#[y%!&TANF!&TAH!#FO,!uW$e!#E<B9c!#[y\;!19y$GG!#EF+!+zg'!#EF'9!%v6+GFO2SGHp!#Ce&!#EF,H!#EF:^!#EF'=p!1bp5!#[9'!}H&5!#E5%<!#E5$m!#EF'!s7&l!#EF$4!#EF-kp!%|U&p+033!#EF0^!tI$!#EF%;!#EF-!|4$:!#EF<`!#EF19c!#EFG0!#EF5!'kj$34!#EF~!#EF:!#VU6lO1SGI!#8Z/`Q6cO4SGJO4SGKQ1]Q5~O1SGLO3SG!#\I$!#>^\J!2'>&Q8H!#Z3$!2P}'95Q69Q7pO4SGN!2#0-!sE&6Q7k!2+S$GO!#<f+SGP!#>^2G=Q8SQ9EO4SGQ!#?f+G<Q9=Q8R!#=D+O!#=D%]!#=D$NQ3CfZ!#>M7!t2-!sy/!th&<Q6X!2RH$!t/Q!#>M-N!#>M-8b!#<S>b!#3&$!x=&8_Q!wa%R!#qK2bO4SGSO3SGTO5Q8c!#<g1\Q8!/K&%8cQ!2LM$2?O2SGUO!#<j,!3bf1Q6i!tF&GB!tF&VO4!s~&7Q9I!#=869!1Qd8!3`+2QGRO4SGW!tK%1PQGR!|t$!#=X0`!#;;+`!#=X-_O3O3fZ!#=X4`!#=X'a!#=X<ZQ8b!#=X-Z!#=X-Zp+03>Q4{!#3U-Z!#=X2L!#=X<!sg$=!#=X@`!u;&SGXQ4{!#=X%!0wE%^fZ!#=X-GW!#[n+;Q8^O2SGY!#=eXG!$JC0>!#=eP2oO2SGZ!#=e/>!#=eLnO!#=e;@!#=e~!#=e$!{-'4!{-$Q8lO3SG[!#=t-b!#=t$G!$J_NG!$J_E!tH&Fn!tH%!1|/,!ur$d!#>$BGF!#>$]!1QX$G!$Ju,!,nL'!#>$'!#>F$!#>$$ZO2SG!#z,%!#>$0!1QA;]!#>$'<!#=v6!#[`'5!}p%4!#=o%;!#=o'!s71k!#>$$3!#>$-j!sF$O!#>$%2!#>$0!#e9$!#>$%:!#>$-!t>$9!#>$<_!#>$1GF!#>$F2o!#>$42!'c3$33!#>$~!#>$2Q!56&9p!4>C%1JO!+#a$SG^Q1]Q3FO1SG_O3SG`Q7]!#=\J7r!2?P&Q8VQ7x!2fK$8U!#UD-8M!#;S+SGa!#=:3OQ8CQG@O4SGb!#>B+GNQ8HQ!2lO$!#<1$N!#<1%\!#<1$MQ3CfY!#=:7!t2-!sy/!#=:%5Q6X!2i<$!t/QSGc!#==-M!#Td~!5M7&3a!#Td$d!#4Q&!2<w0Gd!#r>-eQ=nO5SGf!#>q>a!#4#%GMQ8:O3SGg!#TJ2fO4SGhO5O3SG!01G$!#Sy$lQG!&fG%GhQ1_Q=l!#>d%jO2O2SGkQ!#>g0GWO3SGl!se&8d!#T`7!%+n$!#>N,SGmQ!#>Q8MO4SGnO2SGoQ!#>T%MQG`O2SG!#_`$!#>X+_!#<;+!s1&QG`p!30r$SGqO3SGrfYO4SGsQ!#>b1_!#>b'`O1O3SGtQ!#>e7YQGfO7SG!#rd$6Q1SfYO2SGvQ!#>k'Yp+03=Q4xO4SGw!#3a+Y!#>n2K!#>n0SGxQ2GQB_Q!#>c=_!uE+yQ4x!#>c%!%-o%]fYO5SGzQ!#>f+n!#>f+:QGIO2SG{!uV%|Q!#>iS9!&2-0=!#>iH8m!#>\/=!#>\LmO!#>\;?!#>\PSG}O2SG~!#>b[9K!#=@%NO3SH!'0y%!#6k>!zN$M!#6k%QG_O3SH!wk$aO3SH2Q79Q9!&2h6!3th%QH!#CS%!#?F49^!#?FK9U!u+%!#W[+!u%?ep+01O!u%1!#X2&!#?u5!3tA%QH3O3!#@#+Z!#@#Y8!$I3,!2e;%!#?u-!1j8+8mO2SH!$HN$O!#?u/H4!#?u:\!#?u';!#?k6p!2ej'!$Ng%!#?d%:!#?d'!s71j!#?u$2!#?u-i!sF$O!#?u%1!#?u0\!tI$!#?u%9!#?u,!#AP$8!#?u<^!#?u2Z!#?uGn!#?u5!'\s$32!#?u`SH5O2SH6O2SH7O2SH8O2SH9O2SH:O2SH;O2SH<O2SH=O2SH>O2SH?O2SH@O2SHAO2SHBO2SHCO2SHDO2SHEO2SHFO2SHGO2Q3xQ3=QGcO2Q7]!#<a,HGp+01IQ7]QGiQHFg030<SHHQ1KQ=n!}y$!#S?H!#S9'SO3O5f0O5O3i3q1z!uV$!07;$3!#<8A!#=&&8:O3O5Q=nO5O2QGhg030ZSHIQ!#=&$2SHJO6QGie!u,$kQHEQ!u$/!#T5&!#RB$7f0Q!#T$$!tX%SHK!sT'mQHK!-lx2!w/$L!0>1?!05A%SHMO2SHNO!-jg,HLO1SHO!,PK2HMO1SHP!xo$3SHQ!,VOBHLQHO!,UX%HOO2QHN!,VO%HP!,VOUHMQHP!su'P!,XY%7O4SHRQHQ!-mF5`O2SHS!17sAb!u}'TO2SHU!u}0SO1SHV!u}4TO1SHW!u}'X!u}DSQHV!u-'VO2QHU!u}'W!u}WTQHW!su'W!,YN+_O4SHYQHX!-mk>c!ud'ZO1SH[Q!,?Y$41QHZ!s>%\!-7:JdQ9LO5!su']O1SH^!su-]!s>%_!,ZQ+!~F$`O1SHa!sN-!s7$bO2SHc!,ZT/dO2SHdO1SHe!sT-!s7$fO2SHg!18&J!-}_%SHhO1SHiO2SHjO2SHkQ2!,YU,Hj!#?2'!x\%!sK%lQHjO!,Y`+Hj!,Y`-Hl!,Y`+HmQ;!}l$!-mg%UO2SHn!t10?U!s`+?VQ?U!s~-?U!s~/?V!s~-oQAT!s~$DQF!/L^$SH!,^m&FQ!,YJ1FH!,Da/!s+%SHq!,UP%!5'?%HrQ>I!,UF2D!,Hc/!s`'s!,Y6<!,6`9!,7J%DQ5u!#J#$Ht!t6&5u!,W[:!v#$?!tL5u!u-&!-8;$SH!/VL%!s9$!,WX4P!u88!/VX%1a!vZ&!/VX+1aO!12f3c!sL&y!sm3z!,Wg%b!sG&{!-5F/!-2>&!/R9'!sn%O2QHyO!,Im+H|!-5S%!t5'}!12o5d!sB&!-%5%H!-%50SI!-kj&!sN&I1!0<T5!5@V$SI2!#NX$I2!,J30I3!/RP%!sN'4!,X311f!+o;%!,J7+I5!,MQ$!sA&SI6!,X311g!s?&7!s3$!s_,8!,MT'!sI+9eSI:QI9!,X6%!189%I;!,X6/WQ!,Pz'!,VJ$!-5]&Q<>!vs-I<!,X@%!0B9%I=!,Q+%<CQ2IQ<B!,P|0I>!,X8%!/Xi%I?!-cK0N!vQ%>N!vQ2@!,X8%!-rV%IA!,X82Z!,P|3IB!,X8%!-=-%IC!sZ,Amp+03!09@'SID!,X'+!,`/%IEeSIFQIEQ4_Q!,`b%SIG!12V5AO2SIH!vM'?Q4bQIH!|`&Q2D!s3,!t=,IQ4c!s>'SIJ!12V;BO2SI!0Fz$SIL!zQ%I!0F^0SIMQ4fQ!sL+N!12\;CO2SIO!sM&!%gD%I!-:J0SIQQ4iQ!sL+R!12b8DO2SIS!sJ$!w80TQ4jQ!s?&SIU!,Y,8EO2SIV!sJ&WQIV!sf,X!,Qw%!sE+YeSIZQIY!,D+G!{4%!,]n%I[!{40h!{43!5O5&QCZ!w_/\!{4&!,]x%I]!13#5!0>5$SI^!wV&^!{I2_!{I&!sN'`!0>E5j!sB&a!wM&a!wM2b!{V&!sN'c!{V3k!{V5d!{V&!161%I!0>y-!uK$l!sR,f!{V,!0Aa%IgeSIhQIgQ4_QBP!#31%i!,YJ+Cg!#6e-!s5$e!{I'!s3+!t0,jQ4c!s>'SIk!1-];SO2SI!/c9%Im!vq&m!#6t1n!{I$!sL'o!1-c;TO2SIp!sM&!0>m%I!0>m1Ir!{I$!sL's!,Z2/!sp+UO2SIt!#7-4u!{I$!s?%SIv!,Z?8VO2SI!,q9%IxQIw!sf,y!{I'!sE'zeSI{QIzQ1!1-o5OQ1Kf1O2SI|!,DQ'!,3uW!5+~$!,3u'IO3SI!-iD&!saAI}!sa0!-:G%!}T$~O3SJ0!sl&O7!,2t@Q!#Mj&f0Q1_f!,tx,SJ1!wp%J1!s@%!t+$J!#V'&12Of0!+I32^O4SJ3O!4{X$!#W/$!+IW3]O4SJ4Q1_QJ!0pK,SJ5!t<&5!sA&!#7C%!,&I~!,&I~!,&I~!,&IA!-h[[ng0325SJ6Q=mQ!#PN$!#MR$H[QH\QH^QH_QHaQHcQHeQHgQHkQ!#IZ'HnQ!#Hf'HpQHqQHrQHs!#GF0!#G^-!#GR?HtQHuQHvQHwQHxQHzQH{QH|QH}QI0QI1QI3QI4QI5QI6QI8Q!#Ap$I;QI<QI=QI>QI?QI@QIAQIBQICQIDQ!#>v$IGQIIQIJQIMQINQIQQIRQITQIUQIXQ!#:vLI[QI\QI]QI_QI`QIbQIcQIdQIeQIfQ!#7Z$IiQIjQIkQInQIoQIrQIsQIuQIvQIyQ!#3g;!#3],!,AHVJ0Q5eg033MSJ7Q1KQI~Q18Q2N!#^:%!,F?f!,Ll/J8!,BT_!su%!#5OL5eQ!uN,I!uI+!,g:FSJ9Q1KQ2IQJ2Q2!#BL%2Ef1O2SJ:!#;Q+1_f2!#4K-!,n<%J;!6Z6%!#9-$!s++!t$$<f0QJ3p!'ij&MO!52O$I!s|,!#5:$IQJ5!sm&!#52~!#52~!#52~!#52wO2O6!wN&=lQ=n!xg%=nQ!#w8$eQGhQHJO6Q7]QGmQHDQ5}QGlQ2hQ1lQ5}Q!4rc&QGB!#lH%!#wb$1!#vw0LO4SJ=!$7@12!#wp,2!$7@'!2%&$!t%/9KO3f2O3g0340!tO$3Q5}!sq'RQ6l!4b<$!sq&0O1Q!33e&0120!#d$&v!#=j'!s[%Q9TO1SJ>!z:&>f0!sZ'3qSJ?!s]'uQ!s2,t!si/!#eA$If0Q9V!s`,!#b8+H`!#e$?w!#\Y%J@O2SJA!#b%'Hb!#ay2J@O1SJB!#F/$SJC!#ayC`QHb!#a&&bO2QJA!#ay%JB!#ayUJ@QJ!-=@&!tT$BO<f;O4SJDQJC!uf-d!#dkAf!uh'EO2SJF!uh,!1xT3JEO1SJG!uh'H!uhDdQH!1xT&HfO2QJF!uh'G!uhWEQJG!uh'G!#dc+cO4SJIQJHQ4>QHhO1SJ!5xH&HiO2SJKQ4>!1$z$J!#]Q&>4O2SJMQ4>!0?n$JN!s?&?SO2SJO!s?$YO1SJP!s?'[O2SJQ!-r0&YO2SJR!#aS/AY!#a5'AZQAY!#aS,AY!#aS-AZ!#aS+JSQB;Q1!1rw0AaO2SJTO2SJU!t10JT!#ci1!sK%VQJT!t<-JT!t</J!#bi,JW!xB0B>O2SJXO2SJYQ!#c#%!1V\$SJZ!un&F5!#_I-5!5K~1SJ[!#`o%F!#Oh$J\QC8!#`e2H!#R;/!s`']!#bwS!t8%Q!t8&!#hy%p!2}=%!tB2S!tB8_!0xd/5O2SJ!%N,$SJ!#iH&J`!#cj:7O!#cj7Jb!tg&!/JV$SJc!tg,R!tg5T!tg8d!#cj%!#`]%Je!sj+1e!wG/I7!s`3f!#c]%!#`c%Jg!#c]/g!#c]2!#Sx'I7!#Sp,Jh!#c]%!#Sr%Ji!#c]5h!sB&jO2SJkQ2IQJj!#Sj0Jl!#c`%!sQ'm!#c`5!1r&$SJ!#:u%Jn!#Sa0Jo!#c`%!sN'p!#c`2j!#SX3Jq!#c`%!sA%SJr!sZ,<!vc$k!sR,s!#cS+!0:v%JteSJuQJt!#[E%!#`{%Jv!#[E/[!#[E2!#`s$O2QAm!vi/w!#[E%!#a:%Jx!#[E%BKQ2IQB!1yu0SJy!#[0%!-wz%Jz!#[0/C!-_q%C!0$q1J!1c%%!-C'&J!1c%2!1qk&!vD/}!#Z{%!sA%SJ~!#Z{,Np!$Jz$!sR&K!-rs,!1r#%K1eSK2QK1Q4_!#`/'K3!#cS+IV!#cF0!#_g$O2QI!-@,-K4Q4c!#`+'K5!#c>;FO2SK6!sM&!}2$IQK7!}80SK8Q4fQ!sL+9!#c>;GO2SK:!sM&!-m>%K!-m>0SK<Q4iQ!sL+=!0yn0!1qi%!vn-K>Q4j!s?'SK?!sV,<WQ<U!sN,@!#ZN%!1qp&KAeSKBQKA!#NUG<aQ<dQ<eQ<gQ<hQ<jQ<kQ<mQ<nQ<pQ!1kF&!#\>'KC!#_U+Iw!#_U/!#[v%O2QIx!wX/D!wX$!#\;%KE!#_M;!xt$F!sM&G!wX&!1{10SKH!wX$!sL'I!#_M;XO2SKJ!sM&!0Bv%K!0Bv1KL!wX$!sL'M!#_M/!1j#&!wX/NQ4j!s?'SKO!sV,=8Q=!04V+KP!wX&!1j-&KQeSKRQK!7,c$!#R?<!#^v]!#Q6'KS!sVD5e!#Po+!#^RMf0O2SKT!#F}$J1!vg&!#^:7bO4SKU!#^:@aO4SKVQKV!xX&!~=$KV!#Px,KWO!#^2~!#^2~!#^2~!#^2{6lQG3O1SKXg034LQ=tQ!#Ie$!#F~$JJQJKQJLQJMQJNQJOQJPQJQQJRQ!#E>'JUQJWQ!#Cv$JZQJ[QJ\Q!#BjUJ^QJ_QJaQJbQJcQJdQJeQJfQJgQJhQJiQJlQJmQJoQJpQJqQJrQJsQ!#<T$JvQJwQJxQJyQJzQJ{QJ|QJ}QJ~QK0Q!#9Z$K3QK4QK5QK8QK9QK<QK=QK>QK?QK@Q!#6<pKCQKDQKEQKHQKIQKLQKMQKNQKOQKPQ!~vG!#]-9!#\Y,J!#[4C!~#$RQJ!/lf+!}p%KU!#Fa%!sS$!/8#%!}L$!#Z/~!#Z/~!#Z/~!#Z/|=vQJ6Q=u!}%m!#h:Q!}%~!}%~!}%]J9QJ<!{g+P!{l%!#c,3KW!#:=%W!#c,~!#c,~!#c,~!#c,~!#c,-tQKX!wN&XQ=v!wN$QG7QHIQ!%P,$2O6f3f0O6i3r1EpB013rf0O1!#bx%2QJ=O3Q5!$%_&!#aw$4!#aw,4!#aw'f0n01000010!,s6%f0O1n20!s<'211000!s'$!sF%!#bQ%7]QGoQHCg034h!#dV0KO3SKYQ1]!$X%$!tc$Q!s7,O3SKZQ5pQ5p!tL+!t++Q2cQKZO1eg035D!sV%5!t;$pQHB!$dc%!$`K%!s'$!$XY-6cQ6cO3SK[Q4M!$LM$!$`v'Q7]Q!s>$!#^4%6cO2Q4!3-k$Gp!$JR$sQHAg035`!$]z-ZQ3FQG^QGyO3SK\QGrfYg00db!sK-K\fqfYQ!-}i48Q;SO4SK]Q!-}i7J!-#$$K^Q1_QK!2\}%K_O4SK`!-}l$KaO3SKbfkfTfX!-Oi$g00f`SKc!tN$QK\O2SKdQK]QKag037!$uZ$!u$%QK]g038Y!s9&yQ4x!td%2V!#x4l!$@`W!#x4~!#x4~!#x4X!s%:!6@t+!-Kv0Q!-L:+!-KF/9Q5XO4!6>w0!-K|+!6?w,V!6?C2!-KV~1!23V$!-Ie:9!-KV'Q!6=l9o!-9wrQ!60p&!#RL%p!2'`%45p!-2d&6QKKp+04:QKJ!60X-p+01Pp!6v&%!&X]$Dp!'j'&Rp+03Up+03V!60[8KF!#O$~!#O$~!#O$~!#O$z3{p+028O8O5!-^[%KdQK`Q31Q7T!w_1!-1D'K`O3SKeO2!#lz&!6~vQ3b!2v[:!s$%Q!t&%!t#$6]!tC0fQ3!%-e%!$~Y$Kfg00i!&lV%1_g00j\!t[7FQ2S!t522!t5$!ss4khSK!73\'QK!-x{%!sQ'!sN,m:SK!74{'QKh!sN/!s$'SKi!$in/!$hO&!$iI=ap+01K!${9&KjQGXO3!#{X'!5^#%!wP+!#;Q1!2?l%Kk!ta$k!#;Q%lO4SKm!#qF$!vo/mO3!$io'!#?w$SKnO2SKoO2Q7TQKiQKoQDSQ16QKnQG^Q7]!u9%QG^QK\!td-QG^O1SKp!x$&7QKf!tQ$pQ7?!sB$O2SKq!v1%rQ7YQ1l!sm&G^O3SKs!s~,GyO!1w9$6QG^O2SKtO3!#<V~!#<V~!#<V~!#<V{!#bKv!-M]'!-N_GD!#bx'u!$AwN3A!}E+3A!1Pz%_f0!7?d$KvO2SKw!#b_+p!7Kb$!ss$!#N|%p+02F!-E-%F!|Y&x!~A,x!sz'!sF%3W!{6%y!#:M~!#:M~!#:M~!#:Mz!wn'1JQK!~|$zQ27QK_!#J&'!x[%{O2SK|!/O:%!sJ46c!x$%}O2eQKreO4O4O3O3Q!#J-+QK`O3eQ!-E=$Kd!-E=$O:g03:9!%$f/QG^O4O7Q7]QGtQH@p+01H!s4$uQH?Q7]Q!5+J-Y!4XGAGe!1P;8=nO!1P,3SK~!t#0!0g'H!t0$1SL!$v?$!%'T0L1!$wv0!$nx$!3^}?8`!su%!#;7$3!%DV+!37oBL2!4+r>SL3O2SL4O2SL5O2f5Q7]QK~QL5f4Q7]QL1QL4f3QDSQ1MQL3f;!#R4&mQ!$si1!u`&3!%-Q+!tiD0O4f;!ti3f7f!5Mw,Q2G!xGQf!xG9GhO!1UN7!xDS!$5K%!xA3!x>Ub!x>%6!x>T6!4]>BO!#Yy$u!#U}$vQH>fW!s1$wQH=fS!s1$xQH<f1Q7]QB_QH;f0Q7]Q6xQH:Q!5e`B!#:;Ug03:iQ1!2YB&6vO2SL7O2Q3t!-fJ,!$GcB5eQL7!#urC!#Aa%6!0Jg$!$5U%!6+\$!5fh'6x!v:$6yQH9!#YX&W!#Yl$GzQH8g03;LSL8Q!%5`6p+02cfYg03<_!#YL&3`!#WV+=!sV,!#Y>4!su$0O2SL9!%7l$L:Q!3ou&!t$%p+02ep+01jp+01iQ!/W}+h!#<r'!/WU+1O3!$@F+!#EH&f1!$7\$!%tU&f1!$2Y,13[!#8''3>QB!#H%%BfQ4{!#Ey+3jSL;Q!tk$Q7T!tG5!uJ1{!uJ$Q4{O4SL<!ta7QL<!tb0:!tb==!t3,L:!#Gs3L:O3Q4xO2O2SL=Q7]!s\+L9!sQ%4x!sF$!#[y~!#[y~!#[y~!#[y~!/=4S!-n`FdQ!6iE<!$bQL_!2fB&0O2!#Zr-!/;]M7!$aR%<!%?}$Q27f1!$SD$!7s[%!#w`,!s+$Pf0QKJp+04:p!63E$!#4&%!zm$49Q1_QKF!sd&!#FU~!#FU~!#FU~!#FUx!#R>~!#R>~!#R>~!#R>~!#R>8KS!#P{DKT!$%>+JO1SL!x7$!#cJ$KF!#cC~!#cC~!#cC~!#cC|O4QL=eO3!#Ne%L;O2O6p+02Y!#qO~!#qO~!#qO~!#qO~!#qO-!/?X0!/@>%vO2Q5J!/?U3Q!/?S<!#qf&6!s65VO4O4!73P-!73M73O2!/?j+Sf6!#rO/6!sQ04!sQ$!#rKO!#=}@c!/19O!7-^D!7,qD!7,<D!7+_b_!$C|/!sr+DE!//'jQ!yc55rQDJ!s%,2!8/J$2Q!/+t$6O!$V9/!s+>!/&-C!#aF%!#u62!/$\/:!#u-?VO<!ua$I!tk%p!3JY$!#8Z~!#8Z~!#8Z~!#8Zx?Q!#Rw72cp+01LfYg03>5QGyQGyQ39!sM$:O2!s-$V!sX7p+01G!#Bw~!#Bw~!#Bw~!#Bw~!#Bw9!#ZcA?IQ1!%0V,!8C9$!#4\0!#m[D7Q39f0!sc$f0!#m=&Q!#Ce-39QKF!yL%!$$2~!$$2~!$$2~!$$2|16!#|$'GXO3f!$;K01KQ3V!6Z^$T!#ZM+:!#Rn$!6K;$!s7$g03?lSL!&GN&3Vf!4uV%!sn$!6E{&<!#3M81LfqfYflg03A?!sF3QKb!sD$TfXQ1!%lA-!8Qy%g03B]QGEQ4}f1O3Q2c!#^A'!#f0$7]Q2c!u2,<!/i$$If3Q;Y!#\A$@O1SLA!sI$!sO&!#o4%!34P%LB!sZ,1_QLB!#~:$LC!ud$1SLD!$<|$L@f1Q7Y!#]m,!/BI$If4!vF&=Q!vA/!'/:%O1i3s2H!/50$sQLAeQ7]Q!s{$g03D4!$<u'cQG9fup+01d!tl%3HQG8f3fof1!$U1~!$U1~!$U1~!$U1{!s%:!$;44R!$:[7!#HA2!$;93!$:m~!$:m3DA!$:U~!$:U5A0p!0Oz%49p+048!$:E$=<p+04>Q=;!$:M2T!#Dm&!';%$Hp!-:1&Vp+03Yp+03Z!$:M8=!#DT~!#DT~!#DT~!#DT{<!#6g-1N!#63-!#4^&!#5S$O1!%n=2@O2SLE!2CQ0EO2SLFO2SLG!%k'-LEO1SLH!%,F2LFO1SLI!t,$3SLJ!%,FBLEQLH!#rg%LHO2QLG!%,F%LI!%,FULFQLI!su'I!%00%<O4QLJ!%n#5eO2SLK!ue&HhO2SLL!uZ0KO1SLMQHlO3SLN!uBDKQL!$O]&LMO2QLL!%mG&i!%mGVhQHi!%0Y&i!%/b+dO4QLNQ4>Q;jO!0},'mO2Q4>Q?Q!s9+!2G+$>QA!s9,AS!s9&V!s9,XO!0|'&B:O2!%-9/!s7$!v+%B;QB:!%--,B:!%---B;!%--'Q;!0FP,JX!sx2!s7$!sZ%JYQJX!%/$-X!%/$/Y!sx,<6!sx$DQ!7kf&!u0%58!%&C$5=!#Rh-!%'^%G!$|8%!%'[&G!%'[4I!%'[5!#<fTcQJd!%,w/6O2SL!%^F$!t=&LO!%,t:8O!0xe=S!u92S!u95U!u98Dp!%g1,!sd&1f!vK%Jk!sR1!~q$!%+o$!%,Z/h!%,Z2h!$y}&Jj!$y}+!%,W%!sB%!$yy/!%+X$IQJn!$ya/!%,A%!3x%%!%,>4!%+:%L!%Fv%L!0uh6!%+z&!%+\+F!$yF,!%,'%k!sJ3Gp!8i7$!sL'!%+}&!%[b%LQeQLQ!%+z%!888%!%+w-\!%+w2\!%+w&BJ!v-3!sB&!%+q%CAQ2IQC@!wq0!%+n%!%+7$!%`u5!%'t%L!2<l%LR!u~6!3wI'!%+>'M!u~4!3%O'!sJ+Op!&g8$!u~2!2?b&LSeQLSQ4_!%'t&!%+Y+K6!%+Y/!%'G%O2QK7!ux0!s@'!%+S/!%'F$IQK;!{W0Q4f!%'C&!2~j3!%'&%L!6jA%LT!uz3!%'f'!%'J+!3%q1!3%#+!sH+YQ<X!ut1!2>z'LUeQLU!xr&h!xr5i!xr3!2}^&QI^!xr4i!xr/!uz%!%f3$IQIa!xz7j!xz;!%em%LV!u~&V!xz7k!xV3b!xz5l!sJ3!tF$m!xz5!2>S%LWeQLWQ>^Q>_Q>`Q>aQ>bQ>dQ>eQ>fQ>gQ>hQ!2~J&!%,b&!%-G+KF!#3J-!%,5&O2QKG!yF2F!#3F4!%,4$IQK!1c/3!$Yc&!2z\3!%+p%LX!vF&X!yF4!3pU'!%,8'7!yF2!2|q'!sH+:Q=9!yF2!2:p&LYeQLYQ!#=b%!$&dS!7vD9!$7K95n!#JjDe!$J6+O7O6!#Ja+!t8P!$KE@G!#le0!tbGH!tb-!$+&PG!%/I$!#X5'Kv!yW$!7l3&!yE&!--7$Q!6{f'M!0hA$!sP/!s++!$+S,fqp+02Lf!{g$!#K{$!#Vv/2!$V%%LZfp!t,%pQ1_QLZ!t,+O1!#LD~!#LD~!#LD~!#LDwi3t3FA!s]%t!$p^%g03E!1K86<Q;!1K85LBQLCO!8`E'3O2ei3u2HXpB013ui3v2HC!s2$v!#^l/9!#rT%7]QG|QH7g03FYp!&MQ%QGJp+021O4!sF$~QH6QDSQ5}QG}QGIQDS!&MXE!63|'8f!&MO,!62:4Q2k!si%DS!&f-3Y!si&GY!sL'!&N@7!&N2-;!$jL%1!&Mx2k!|I$!sZ&!&Mx0=!&Mx@!sL&:!#`~$!ti&!&~X&G{!ti,!sO,!tq2!tn-!%9e$L[QL[O3SL\!tw5!&Vj$L]!sc'!tw-<!tw%SL^QL^!t}1SL_O2g03H8!x4'!x1%3Q7]QL\QL_!#O&&[O!t]$L!1LK&L^O2i3w2Hi!wW$w!s+$A!$L`,!$a?$H5QG!+s=$!z7$!&PZBGVQ8iO3SL`!&NLD!&mh%!$d%%La!&NO$Lbp!''m%LcQ8j!7D<&QLa!v|0!73c$7;QLaO1SL!8iM$!sF%!$b9$LaQLb!$c9+>Q1_QLdQ7?!sX$!y+$2!&Q,,!67t?!&jQ&!uD?!#dn$!&Pj/Lep+!68-:!#j?&LeO3Q!67qQ!67E$!66G-[f1Q!65-0[!x~%!64j<]f2Q8xO4Q!63pVQK!y&-!vM5T!vM0Kj!v,&fp!%Na$Q79Q!&r'%!xJ%KjO2SLg!|K/!$iJ$7;QKjO1SLh!xN4KjQLf!xN+Kl!xN$hQ7?!sX$!xN42j!tA$!xS>H0QH2!wp+SLi!ws5H!}<$jQ!&Ub&8g!&nc]UQKk!#Cd$Klp!3iw'LkQ!&Um-8!9A{&!&t?,lO2SL!s'$mp!&TA&!s{&!0%]&1L!#>,%nQ2[!$DZ'QLmQL!z%+!#?[&!$UI&Kk!&V@%9p!6<p5p!&nO&2!'R'%!&V/%8QKkp!6<j$!s82h!$P]$0Q!$nZ$!s}%g!sH$!tO$+02o!&VC0Z!tL$!&VC%7!s[$!&VD&!u`$6!&VD<\!&VD18g!&VDGl!&VD5!7YJ%0!&VDPQ2E!#8u&!{o-gQGq!{T${!{T-G^O2SLoO3SLp!{W-!%-N$p!x#&qO3SLr!{U,G^QG`O3SLs!{X'_QKqO2SLt!{N4!'6;@L`QLc!#4@/!tO%2EQ7BO3SLu!{Y/!#6B$!yp$2EQLl!{W92d!{W5SLv!ty$lQ2d!7Rt$Lw!{e-SQK!3|y%K_!y'+SLx!sI$e!|60!$Y8$!tR'!{n+k!sX%y!|K+!$wU&l!sX+Ly!|s$!sO%z!x2%SL{!yN,YQK^!{]&8!{S7p!6qz'!#]O%0!{L&7QK^!{L&!s82g!{^$2o!x=$!9#r&fp!+y;&p+02nO>O4SL|!tV-!tP$!{a&6!s^$!{a'!}@$5O6O4SL}Q2e!{d6[Q!9TM,Q2gQLl!{eHk!{e6!-BR$2o!{e1SL~!v\&M0O2SM1O2SM2O2SM3O2SM4O2SM5O2SM6O2SM7O2SM8O2QHHQ3<Q3yQ3<!zD/3<!s1'f0QLg!|9$Sp+03_Q8^O3!%:>'20000QLgO!#~2$0Q3x!sj+LoO2g03I[QGIQGI!s3$J8QGIO1O6QL!%9T$LrQM!3o;&LqO2QLr!s>%sQM7Q7YQ!$z$/_O3QKt!#Ar%tQM6!$Nf~!$Nf~!$Nf~!$Nf~!$Nf:u!$NfEwp!$x77Ky!$1n~!$1n~!$1n~!$1nxK|eQK}eQLt!|s%vQM5QHH!#:;$O!9\k+!s6'!#:S&f0!#:M/!#BX$!#9}$!#BK&Q2E!#BL;!#9s6i3x1o!sH$!1rz&2EO2SM9Q!#8#$!'O]$21O6QLv!t|%wQM4g03JZSM:Q!#`G$1!9SC/3aO4SM;O2SM<Q2IQM!&3e$!s`$!s7$!sU2bO!0Gc%!sv'p!2Ov%M=!0H'$2m!&5'$LwQ!s9+n!s9%!sY/nO2SM>!sF,!tB'!s9'o!t40!'45%!uU$lO2SM?!%$x%!3p?$!sE'Q!9h@$!so$!sH'm!sH,>!sH,!tY-30O2SM@!tF%3!$5E$!sh$!s9'1!s9$SMA!s\01O2SMBQMA!sR$B!sR&!9a#$QM:QBGQ27QFS!sv+!s7%;B!sH2!,2J'[O2!sR2!sA%F!sA-M:Q<;!s~$A!sR+!s7&7!sH+27Q!+Zp$=O2SMC!$l3'37!uO&!s9'>!s9%M:Q2dQ2m!#;R&DQ2mQ2d!s5'E!sZ$DQMEQM9Q2df2f0!#48%e!sP$m!s8%Q2dQ7]!#AN$!sb'FQMFQ2dQM!8O#$fSMGQMG!0yw%g!s:$e!st,!sJ%!s+$gp+02DO!8P>$h!s+$ip+028!s9&j!s+$kp+02<!s9&l!s+$mp+02;!s9&!923$op+02:!s9&p!s+$qp+02H!s9&r!s+$sp+02G!s9&t!s+$up+02F!s9&!#\b$wp+02E!s9&!93~$y!ty/z!s+${p+02Q!%P}$LxQM3!#D$+K{p!#C`$!x{$Up+01!-K/'!sH/!'|Q%!xq%7!xq$!sR-!sO-!,z{&S!sE+O2QLkp+01A!#MW'!#MT$3!1m9%!%vh%8r!#WR$!tL0!sR%M!%,Y$MHp!#NJ$!tY,:!tY+M!tY-!sO%!s~0M!tY&!t$2N!t$&I!sW-!t$%;!t$+N!t$/!-2[$!u[&Y!sE3;[!s~&!3_Q%MJ!sy'QMJ!sw'!'@O$f!52f/1P!v,+!3`a-3=!tT+P!t5-!sY%Q!sY+!#~y%9m!s=$!sO$!3Jc$!3H7$?_Q?aQ?cQ?eQ?gQ?hQ?jQ?kQ?lQ?mQ!3DE$?pQ?qQ!3B8$?vQ?wQ?xQ!3@z=?zQ?{Q?|Q!3?SC@0Q@2!2Xg%@5Q@6Q@7Q@8Q@9Q@;Q@<Q@=Q@>Q@@Q@AQ@CQ!3:?$@FQ@GQ@HQ@IQ@JQ@KQ@LQ@NQ@OQ@QQ!37,$@TQ@UQ@VQ@WQ@XQ@YQ@ZQ@\Q@]Q@`Q!33|$@cQ@dQ@eQ@fQ@gQ@hQ@iQ@jQ@kQ@lQ!31+$@oQ@qQ@rQ@sQ@tQ@uQ@vQ@xQ@yQ@{Q!3,o$@~QA1QA2QA3QA4QA5QA6QA8QA9QA<Q!3&ca!14'VL!$NK0D8O!0o=N!15F\!1iLO!15,,O!4Y_Y1!0bi$!'$k$Q=Vf!#\f%I!&Kk%!sP&D9Q!4Xo$!},$K!},,!4`m$f!#Z/,!#r:6p!3$k+op+03B!13\+!t,$ABQ!3$%&ADp!2`F$!0]J~!0]J~!0]J~!0]J~!0]J%i3y2F!0jt$y!s+$!2C1d7]QL{QM!:#Y$3K7SMLQLzf0QM9O1SM!,/M%2{!sO$|QM1fV!s1$}QM0fUQ2eQMLQL~Q!sP,!#lR+!s$~4O4i3z4AUX!wG%zi3{4ERR!s4%{i3|4EXT!s4%|i3}3EL!s3%}i3~3NC!s3%~i403A!s[%4!#JD$!,I-=!s/~!s/'!+pKg!-Y}C6N!-\D5OQ:7O4!-vH/}!5nJ,t!-tp>!-Yi1!/nz,!-&$'0Q6YQ!-YGJ!-F}~!-F}8!s-&!5VdMei414EXT!}E$41i423RL!s3%2!}LCi435rest!sU%3!sU'0!sU-!#P~$!sU'43E!t&&4!sS7!t&153NC!sS%5!tWE63AR!sS%6!t$=i473STh!|5$7i483DA2!s3$8i493DA1!s3$9i4:2DA!ss$:i4;2DE!s2$;!t#+0!tT52!tT$<2AL!sj$<i4=3ST5!s_$=i4>4MUT'!s4$>i4?3DSC!s3$?i4@3N!s3&@i4A3MIT!s3$Ai4B3WM!s3%Bi4C2m!st%Ci4D3t6!s3%Di4E3t5!s3%Ei4F3t4!s3%Fi4G3t3!s3%Gi4H3a7!s3%Hi4I3a!sg&Ii4J3a!sg&Ji4K3a!sg&Ki4L3a!sg&Li4M3a2!s3%Mi4N3t!s3&Ni4O3t1!s3%Oi4P3t0!s3%Pi4Q3ra!s3%Qi4R4AUX!wj%Ri4S4ER!wx&Si4T4AE!#8`$4Ti4U3HP!s3%Ui4V3RPm!s3$Vi4W5body1!s5$Wi4X3MI!sO%Xi4Y3WMz!s3$Yi4Z3MU!s3%Zi4[3m3!s3%[i4\3t6!s3%\i4]3t5!s3%]i4^3t4!s3%^i4_3t!sZ&_i4`3a7!s3%`i4a3a!sg&ai4b3a!sg&bi4c3a!sg&ci4d3a!sg&di4e3a!#O0$4ei4f3a!'DT$4fi4g3t!s@&gi4h3t!s@&hi4i3t0!s3%ii4j3FAh!s3$ji4k3R!s3&ki4l3RA4!s3$li4m3RA!v/%mi4n3RA!~F$4ni4o3RA!vV%oi4p3R!w#&pi4q3S!#g`$4qi4r4FRM!s4%ri4s2!sZ&si4t5errv!sA%ti4u2m!s2%upB01!x{%2!8|n$!8|f$!8|^$!#TU$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$!9|P$B!s+$!{|$2Di4v2HRpB014vi4w3ms!tG%wi4x4p!#4+&xi4y2q!t|%yi4z3GB!s3%zi4{4HPR!s4%{i4|3USP!s3$|i4}2!sM&}i4~2B0!s2$~i503CHKpB0150i514junk!s4$1i522S!}L$52i532WM!s2$3i542MU!s2$4i554DISJ!s4$5i563DS!uI$56i573I!s3&7i583Z!s3&8i593LD!xE$59i5:4HWIN!s4$:i5;4HIW!sO%;i5<3HWH!s3$<i5=3H!s@&=i5>3HMD!s3$>i5?3DJ!v;$5?i5@4DST!v|$5@i5A4DSTX!s4$Ai5B4DST!w$$5Bi5C4DST!x+$5Ci5D4DST!t;%Di5E4DST!vC$5Ei5F4WIN!s4%Fi5G4WIN!vw$5Gi5H3DC!sy%Hi5I3L!s3&Ii5J2N!tH%Ji5K3WB!s?%Ki5L2!u2&Li5M2S!sK%Mi5N2S!sJ%Ni5O2S!ti%Oi5P4SH4!z'$5Pi5Q2S!tY%Qi5R4SRC!sf%Ri5S4SR!tM&Si5T4SRC!sj%Ti5U4SRC!uU%Ui5V4SRC!sl%Vi5W3IDS!s3$Wi5X3CFG!s3$Xi5Y3AN!yM$5Yi5Z3A!u{&Zi5[3S!su&[i5\3FR!y5%\i5]3RAE!s3$]i5^2T!vH%^i5_4SP1!|H$5_i5`2A!x<%`i5a4SP!s4&ai5b4LO!zw%5bi5c3ATL!s3$ci5d2MI!s2$di5e3AU!uq%ei5f3ER!up%fi5g3EX!zx%gi5h2R!se%!2e%$\i5i2E!s8%ii5j2N!}4$5ji5k2A!si%ki5l2m!un%li5m4LBL!uo%mi5n2H!tj%ni5o2nx!s2$oi5p2dc!s2$pi5q2l!s2%qi5r5whave!s5$ri5s5wbits!s5$si5t4mod!sC%ti5u3opq!s3$ui5v2wb!s2$vi5w2b5!s2$wi5x2b4!s2$xi5y2b!{_%yi5z3b!:-E$5zi5{2b2!s2${i5|2b!uB%|i5}2dj!s2$}i5~2z!s>%~i602z!uX$60i611!x{$61i623d!85d$62i633sr!uM$63i641!u:$64i654errv!s4$5i662a!u,$66i672lo!s2$7i682f!sc%8i692F!w0$69i6:2t!y&$6:i6;2t!u]$6;i6<2t!u]$6<i6=2!#5S$6=i6>3s!19}$6>i6?3s!1:A$6?i6@2s9!s2$@i6A2s!{a$6Ai6B2s!|K$6Bi6C2s!t<%Ci6D2s!t<%Di6E2s!t<%Ei6F2!#6w$6Fi6G2s!vf$6Gi6H2a!sn%Hi6I2a!sn%Ii6J2!#>:$6Ji6K2a!sn%Ki6L2a!sn%Li6M2a!sn%Mi6N2s!u7%Ni6O2s!u6%Oi6P2t!sJ%Pi6Q2t!sJ%Qi6R2t!sJ%Ri6S2tp!s2$Si6T2g!s2%Ti6U2s!s2%Ui6V2ra!s2$!$o:$Li6W3LB!{Y$6Wi6X2L!|y$6Xi6Y2!xM&Yi6Z1d!s1$Zo").
Qed.

  Lemma copy_walkU23_p2 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HIWB : is_window_blk s = None),
      forall (HWIN : win = 0 ↔ (@None Prog.blk) = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegs m src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegs m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegs m1 src (zs_cells z0 S (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegs m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegs m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 (AddrU.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      evt psegs (λ ms' : machine_state, implM psegs (match ZIface.sret (Some (iset_self_blk s (Z.to_N (d_alloc_n d))), Z_OK) {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (AddrU.f_fa_zalloc_hook) (AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrU.f_fa_zalloc_hook)) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
          assert (WZ : win = 0) by (apply HWIN; reflexivity). subst win.
          cbn [ZIface.sret rev app zg_log zg_tick replayD].
          apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
          eapply implMD_liftP.
          { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
              [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1]. }
          cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
          eapply evt_cut; [exact HR|]. cbv beta.
          intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A1
                      & E4 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
          subst ms4. rewrite USP in RP3, ST3.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))
            by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
          unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
          assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrU.img_lo \/ AddrU.img_hi <= A1)) by exact RA5. clear RA5.
          unfold HOOK_HDR in *.
          (* the regions and the frame at m3, across the hook (rpres at sp - 48) *)
          assert (ZS3 : rw_cells psegs m3 src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
            by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
          assert (IS3 : rw_cells psegs m3 S (is_cells src mode b1 wbits b2 whave b2' 0 b3 lc dc b4 nx b5))
            by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
          assert (DST3 : rw_cells psegs m3 dst [CB 112 dj])
            by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                          | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
          match type of FR0 with rw_cells _ _ ?A ?cs =>
            assert (FR1 : rw_cells psegs m3 A cs)
              by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
          end.
          clear FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
          (* the new block apart from the regions (kept hidden: lia is exponential in visible disjunctions) *)
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FA1.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FA2.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FA3.
          unfold req_fa in FA1, FA2, FA3.
          assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                              /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FA1 (conj FA2 FA3))).
          clear FA1 FA2 FA3.
          assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegs m3 mz ->
                                    rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
          { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
            intros a Ha HC HX. cbn [outside]. split; [| exact I].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
            unfold req_fa in FAa. dlia. }
          (* zlib 1.4: beqz a0 (not taken) ; mv s0,a0 ; li a1,0 ; mv a2,s3 ; jal memset : memset(copy, 0, 7176) *)
          zstep. bf BG1. zstep. zstep. zstep. zstep.
          eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [dlia| dlia| dlia| exact BODY1| exact MI3|].
          intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xa0)))
            by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
          pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
          (* everything at the memory after the fill, under the old names *)
          match type of ZS3 with rw_cells _ _ _ ?cs =>
            assert (ZS3z : rw_cells psegs m3z src cs)
              by (unfold hide in FAh; destruct FAh as (F1 & _);
                  eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia])
          end.
          match type of IS3 with rw_cells _ _ _ ?cs =>
            assert (IS3z : rw_cells psegs m3z S cs)
              by (unfold hide in FAh; destruct FAh as (_ & F2 & _);
                  eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia])
          end.
          assert (DST3z : rw_cells psegs m3z dst [CB 112 dj])
            by (unfold hide in FAh; destruct FAh as (_ & _ & F3);
                eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia]).
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR1z : rw_cells psegs m3z A cs)
              by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia])
          end.
          match type of ST3 with stk _ _ ?l ?h =>
            assert (ST3z : stk psegs m3z l h)
              by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])
          end.
          destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                      (or_introl eq_refl) ltac:(unfold req_fa; cbn; dlia) ltac:(unfold req_fa; cbn; dlia) ltac:(dlia))
            as (HP3z & AEF3z & ERR3z & AUX3z).
          clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1.
          rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                 HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
          clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
          (* zlib 1.4: ld a0 = S->window (0) ; beqz (taken) ; + 0x13c: li s3,0 *)
          pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & _ & _ & _ & _ & IWIN3 & _).
          zstep. zstep. bt BG2. zstep.
          clear IWIN3.
          (* + 0x140 .. + 0x118: the three memcpys and the field writes (ZiCopyTailU.copy_tail23) *)
          eapply copy_tail23 with (W := 0) (win := 0) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc) (nx := nx)
            (za := AddrU.f_fa_zalloc_hook) (zf := AddrU.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
            (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := @nil byte);
            [dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia| dlia
            | unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; dlia| dlia| dlia
            | (*        (4): NT, as at the first call *)
              intros IL; unfold hide in LDh; apply (proj1 LDh) in IL;
              unfold in_codes, codes_last, codes_lo, CODE_SIZE in IL |- *; dlia
            | tauto| dlia| dlia| intros H; exfalso; apply H; reflexivity
            | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); dlia
            | unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); dlia
            | unfold hide in FAh; destruct FAh as (_ & _ & F3); dlia
            | unfold hide in FAh; destruct FAh as (F1 & _ & _); dlia
            | unfold hide in FAh; destruct FAh as (_ & F2 & _); dlia
            | intros H; exfalso; apply H; reflexivity
            | exact ZS3| exact IS3| exact DST3| exact BODY1| intros H; exfalso; apply H; reflexivity| exact MI3|].
          intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC _.
          (*        (5): as at the first call *)
          rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
          unfold WALL, wlen in MUT. cbn [Z.eqb] in MUT.
          match type of MUT with munch _ ?ma ?mb =>
            assert (MUT' : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176)] ma mb)
              by (eapply munch_weaken; [| exact MUT]; subfp)
          end.
          clear MUT ZS3 IS3 DST3 BODY1 HDR1.
          (* the frame and the stack across the tail *)
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR5 : rw_cells psegs m5 A cs)
              by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                  eapply rw_cells_transport; [exact FR1| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia])
          end.
          assert (ST5 : stk psegs m5 lo (bv_unsigned sp - 48))
            by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                eapply stk_transport_disjoint; [exact ST3| exact MUT'| exact WMT| cbn [disjoint_from]; dlia]).
          clear FR1 ST3.
          (* zlib 1.4: mv a0,a1 ; the epilogue: six loads, release, addi sp, ret *)
          zstep.
          zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep.
          apply evt_done.
          (* the model: the replay's grant, then the counter, then the result *)
          apply implM_modify_seq. apply implMD_ret. apply evt_done.
          apply implM_modify_ret'. apply evt_done.
          (* the POST: what the tail left, carried to the end *)
             (*               (3): this branch is copy_walkU23_p2post (above) *)
             exact (copy_walkU23_p2post d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 errv3 A1 FRM3 SO3 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm HP3 AEF3 ERR3 AUX3 ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 WMT MIT NSC DSC MUT' ST5).
  Qed.

  (*               (3): the mode-check-passes branch (P1 and the granted dispatch) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_mode :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HWIN : win = 0 ↔ is_window_blk s = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegs m src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegs m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegs m1 src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegs m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegs m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 (addr! AddrU.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : Inflate.inflateStateCheck s = false),
      implM psegs (match sbind (zalloc (hooksD req_fa G0) 1 SIZEOF_inflate_state) (λ r : option (Prog.blk * (Z → Z)), match r with | Some (b, _) => match is_window_blk s with | Some _ => sbind (zalloc (hooksD req_fa G0) (shl32 1 (is_wbits s)) 1) (λ r2 : option (Prog.blk * (Z → Z)), match r2 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb0)) (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => sbind (zfree (hooksD req_fa G0) b) (λ _ : (), ZIface.sret (None, Z_MEM_ERROR)) end) | None => ZIface.sret (Some (iset_self_blk s b), Z_OK) end | None => ZIface.sret (None, Z_MEM_ERROR) end) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (if negb ((16180 <=? mode) && (mode <=? 16211)) then Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xfc)) else Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x6c))) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
    pose proof (@ATOP_lo rc) as AL.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_false_iff in CHK. rewrite !Z.ltb_ge in CHK.
      apply implM_prefix'.
      bf B8.
      (* zlib 1.4: mv s2,a0 ; mv s4,a1 ; ld a0 = opaque ; lui ; addw s3 = 7176 ; li a1,1 ; mv a2,s3 ; jalr a3 (the
         zalloc hook) *)
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by dlia; dlia).
      assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))
                       (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab).
      { unfold hook_preR. rewrite USP.
        split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]|].
        split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
                exists rest; split; [exact RL| exact EXT]|].
        split; [unfold RERRNO; exact ERR|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
        split; [exact MI|].
        split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 48) with h by dlia; exact ST end|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_U; dlia|]. split; [dlia|]. split; [exact AB|].
        split; [dlia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
        split; [exact SCH|]. split; [exact AN0|]. split; [dlia|]. exact CFG. }
      unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
      destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
      + (* P1: the state's zalloc is refused: Z_MEM_ERROR *)
        cbn [Prog.mbind fst snd].
        eapply evt_cut.
        { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
            [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1]. }
        cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                              & E1 & FRM' & HP' & ALLOCINJ' & MI' & ST' & ERR' & AUX' & RP').
        subst ms1. rewrite USP in RP', ST'.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x8c)))
          by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
        match type of FR0 with rw_cells _ _ ?A ?cs =>
          assert (FR1 : rw_cells psegs m2 A cs)
            by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
        end.
        clear FR0.
        assert (DST2 : rw_cells psegs m2 dst [CB 112 dj])
          by (eapply rpres_rw_cells_n; [reflexivity| exact RP'| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                        | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
        assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
          by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
        (* zlib 1.4: beqz a0 (taken) -> + 0xe4: and a1,s2,7 ; bnez (align) ; mv a0,s2 ; li s0,0 ; li a1,-4 ; j + 0x10c:
           the failure tail (dest->state = NULL, the epilogue, ret) *)
        zstep. first [bt B9 | idtac].
        zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
        zstep. zstep. zstep. zstep.
        eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
          [exact ST'| exact MI'| dlia| dlia| exact FR1| exact DST2| dlia| dlia| exact DA|].
        intros m' dj' MUf WMf MIf STf DSTf.
        rewrite Z_to_bv_bv_unsigned.
        assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
        pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
        destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP' ALLOCINJ' ERR' AUX' MUd WMf DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
          as (HPz & AEFz & ERRz & AUXz & RPz).
        cbn [rev app zg_log replayD zg_tick].
        apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
        do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
        split; [reflexivity|]. split; [exact FRM'|].
        split; [apply sd_alloc_n_selfx|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by dlia; dlia|].
        split; [intros b []|]. split; [constructor|].
        split; [exact I|].
        split; [cbn [app]; exact HPz|].
        split; [reflexivity|].
        split; [unfold dd_tick in AEFz; exact AEFz|].
        split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
        split; [unfold Z_MEM_ERROR; dlia|].
        split; [unfold Z_MEM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [| exists dj'; exact DSTf].
        eapply rpres_trans.
        { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
        eapply rpres_trans; [| exact RPz].
        eapply rpres_weaken; [exact RP'| dlia| auto| intros a Ha; right; exact Ha].
      + (* the state's zalloc is granted *)
        cbn [Prog.mbind fst snd].
        destruct (is_window_blk s) as [wbk|] eqn:HIWB.
        * (* the source has a window: its zalloc (the second tick) *)
          assert (WNZ : win <> 0) by (intros E; apply HWIN in E; congruence).
          destruct (WINP WNZ) as (WB15 & WINH & WCELL & WRANGE & WNX & WHV). clear WINP.
          rewrite HWB, (shl32_pow23 wbits) by dlia.
          unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd].
          assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; dlia).
          assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; dlia).
          (* the window's cells at m1 (across the six saves) *)
          assert (WC1 : hide (rw_cells psegs m1 win [CB (Z.to_nat (2^wbits)) wb]))
            by (pose proof (rclient_below_or_above _ _ _ _ _ _ HP WRANGE) as WB;
                eapply rw_cells_transport_n; [apply cb_size; dlia| exact WCELL| exact MU| exact WM| cbn [disjoint_from]; dlia]).
          clear WCELL.
          destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1))) eqn:GB2.
          -- (* P3: the window is refused: the state block is freed, Z_MEM_ERROR *)
             (*               (3): this branch is copy_walkU23_p3 (above) *)
             exact (copy_walkU23_p3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
          -- (* P4: both grants: Z_OK with the copy's state and window *)
             (*               (3): this branch is copy_walkU23_p4 (above) *)
             exact (copy_walkU23_p4 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
        * (* P2: no window: Z_OK with the copy's state only *)
           (*               (3): this branch is copy_walkU23_p2 (above) *)
           exact (copy_walkU23_p2 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1).
  Qed.

  (*               (3): P0 (the mode check fails: Z_STREAM_ERROR, nothing allocated) as its own lemma; statement = the local context and goal at the
     branch bullet, from a Show       by               *)
  Lemma copy_walkU23_p0 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegs m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegs m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegs m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegs m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegs m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegs m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HWIN : win = 0 ↔ is_window_blk s = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegs m src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegs m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegs m m1),
      forall (ST : stk psegs m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegs m1 src (zs_cells z0 S (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegs m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegs m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegs m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegs m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegs m1 (src + 64) [C8 (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegs m1 (src + 72) [C8 (Z_to_bv 64 (addr! AddrU.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegs m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegs m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegs m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegs m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegs m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegs m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegs m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegs m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegs m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegs m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegs m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegs m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegs m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : Inflate.inflateStateCheck s = true),
      implM psegs (match ZIface.sret (None, Z_STREAM_ERROR) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegs) ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegs m' ∧ stk psegs m' lo (bv_unsigned sp) ∧ rw_cells psegs m' RERRNO [C4 errv'] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegs m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegs m' dst (zs_cells z0 NS (addr! AddrU.f_fa_zalloc_hook) (addr! AddrU.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegs m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegs m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrU.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (if negb ((16180 <=? mode) && (mode <=? 16211)) then Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0xfc)) else Z_to_bv 64 (addr! (AddrU.f_inflateCopy + 0x6c))) fc None m1 (seg_rom psegs)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
    pose proof (@ATOP_lo rc) as AL.
      cbn [ZIface.sret]. apply implM_prefix'.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_true_iff in CHK. rewrite !Z.ltb_lt in CHK.
      bt B8.
      (* zlib 1.4: + 0xfc: and a1,a0,7 ; bnez (align) ; li s0,0 ; li a1,-2 ; then the failure tail: dest->state = NULL,
         the epilogue, ret *)
      zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
      zstep. zstep.
      assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (HPm : RHEAP st (LB ++ LBL) mm)
          by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]);
        assert (AUXm : rauxv_ok mm ab)
          by (eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]);
        assert (AEFm : allocinj_cells psegs PAEF_BLOCK PAEF_EXT mm d)
          by (unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]);
        assert (ERRm : rw_cells psegs mm RERRNO [C4 errv]) by (unfold RERRNO; exact ERR)
      end.
      eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -2);
        [exact ST| exact MI| dlia| dlia| exact FR0| exact DST| dlia| dlia| exact DA|].
      intros m' dj' MU' WM' MI' ST' DST'.
      rewrite Z_to_bv_bv_unsigned.
      assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
      pose proof (munch_weaken _ _ _ _ SUBd MU') as MUd.
      destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HPm AEFm ERRm AUXm MUd WM' DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
        as (HPz & AEFz & ERRz & AUXz & RPz).
      cbn [rev zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact FRM|].
      split; [apply sd_alloc_n_self0|].
      split; [cbn [sd_alloc_n d_alloc_n]; dlia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HPz|].
      split; [reflexivity|].
      split; [exact AEFz|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERRz|]. split; [exact AUXz|].
      split; [unfold Z_STREAM_ERROR; dlia|].
      split; [unfold Z_STREAM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| exists dj'; exact DST'].
      eapply rpres_trans; [| exact RPz].
      eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
        [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia].
  Qed.

  Theorem copy_walkU23_proof : copy_walkU23.
  Proof.
    unfold copy_walkU23. intros until nx.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS
      ZS SRC0 SRCH SRC8 SRCR SRCX IS S0 SH47 S8 SR SX MD WBR NX LCR DCR LD WIN0 WINP DST DST0 DSTH DST8 DSTR DSTX DSTA DJ1 DJ2 DJ3 HMD HWB HWH HWIN.
    (*        (3): the new premise, hidden from the stepper as the disjunctions below *)
    assert (LDh : hide (in_codes S lc <-> in_codes S dc)) by exact LD. clear LD.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZC_STACK_U in LOSP. unfold ZS_SIZE, IST_SIZE in *.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SRCR) as SRCB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SR) as SB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP DSTR) as DSTB.
    pose proof (rw_cells_bound _ _ _ _ ZS) as ZSB. rewrite zs_cells_size in ZSB.
    pose proof (rw_cells_bound _ _ _ _ IS) as ISB. rewrite is_cells_size in ISB.
    pose proof (rw_cells_bound _ _ _ _ DST) as DSB. change (Z.of_nat (cells_size [CB 112 dj])) with 112 in DSB.
    (* every disjunction and every region cell hidden from the stepper (see [hide]) *)
    assert (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP)
                         /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst)
                         /\ (dst + 112 <= S \/ S + 7176 <= dst))) by exact (conj SRCB (conj SB (conj DSTB (conj DJ1 DJ2)))).
    clear SRCB SB DSTB DJ1 DJ2.
    assert (ZSh : hide (rw_cells psegs m src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))) by exact ZS.
    assert (ISh : hide (rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS.
    assert (DSTh : hide (rw_cells psegs m dst [CB 112 dj])) by exact DST.
    clear ZS IS DST.
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    unfold zliftD. apply implM_getD'. unfold Api14.inflateCopy14_m.
    apply implM_prefix'.
    (* zlib 1.4 prologue: the frame, six saves *)
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    (* the region cells at the current memory, across the six saves; then field by field *)
    (* (r2: each transport opens only the disjunction it reads; tauto over the context cost 95 s) *)
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ZS : rw_cells psegs mm src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1))
        by (unfold hide in DISJ; destruct DISJ as (SRCB & _);
            eapply rw_cells_transport_n; [apply zs_cells_size| exact ZSh| exact MU| exact WM| cbn; dlia]);
      assert (IS : rw_cells psegs mm S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
        by (unfold hide in DISJ; destruct DISJ as (_ & SB & _);
            eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU| exact WM| cbn; dlia]);
      assert (DST : rw_cells psegs mm dst [CB 112 dj])
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _);
            eapply rw_cells_transport_n; [reflexivity| exact DSTh| exact MU| exact WM| cbn; dlia])
    end.
    pose proof ZS as ZS1. pose proof IS as IS1.
    apply zs_cells_split in ZS1. destruct ZS1 as (Z0 & ZST & ZZA & ZZF & ZOP & Z1).
    apply is_cells_split in IS1. destruct IS1 as (ISTRM & IMODE & IB1 & IWB & IB2 & IWH & IB2' & IWIN & IB3 & ILC & IDC & IB4 & INX & IB5).
    clear IB5.
    (* zlib 1.4: beqz a0 (dst) ; beqz a1 (src) ; andi ; bnez (align) *)
    zstep. bf Bd. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; dlia); try clear B1 | idtac].
    (* ld a3 = zalloc ; beqz ; ld a2 = zfree ; beqz *)
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    (* ld s0 = state ; beqz ; andi ; bnez *)
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; dlia); try clear B5 | idtac].
    (* zlib 1.4: ld a2 = S->strm ; bne src (not taken) *)
    zstep. zstep. bf B6.
    (* lw a2 = mode ; lui ; addi ; addw (mode - 16180) ; li 32 ; bgeu *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by dlia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(swrap_mode80 mode) by dlia. rewrite ?(mode_ltu80 mode) by dlia.
    apply evt_done.
    destruct (Inflate.inflateStateCheck s) eqn:CHK.
    - (* P0: the mode check fails: Z_STREAM_ERROR, nothing allocated *)
       (*               (3): this branch is copy_walkU23_p0 (above) *)
       exact (copy_walkU23_p0 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
    - (* the mode check passes *)
       (*               (3): this branch is copy_walkU23_mode (above) *)
       exact (copy_walkU23_mode d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
  Qed.

  (*                   (2): [copy_walkU_proof : copy_walkU] (the source         's l.1221-1245) is NOT in this edition:
     ZiCopyWalkU.copy_walkU (        , not mine) has no premise linking lc and dc, so it does not follow from
     [copy_walkU23] any more; see the header. *)
End P.

(** ** Layer 1 from malloc's and free's contracts (assembly discharges them, as for HookUProof) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

  Theorem copy_walkU23_ok : copy_walkU23.
  Proof.
    apply copy_walkU23_proof.
    - exact HookRawUProof.zalloc_hook_denied_ok.
    - exact (HookRawUProof.zalloc_hook_granted_ok MALLOC).
    - exact (HookRawUProof.zfree_hook_raw_ok FREE).
  Qed.

  (*                   (2): [copy_walkU_ok : copy_walkU] (the source's l.1262-1268) is NOT in this edition, as
     [copy_walkU_proof] above. *)
End Discharge.
